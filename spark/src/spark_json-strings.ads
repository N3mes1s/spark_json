pragma SPARK_Mode (On);

with Spark_Json.Utf8;

package Spark_Json.Strings
  with Pure, No_Elaboration_Code_All
is
   --  Recursive Ghost specification: Input(Start_Pos .. Start_Pos + Length - 1)
   --  decomposes cleanly into valid RFC 8259 JSON string characters
   --  (no unescaped control chars/quotes, valid UTF-8, valid escapes & surrogate pairs).
   function Is_Valid_Json_String
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Boolean
   with
     Ghost,
     Global             => null,
     Subprogram_Variant => (Decreases => Length),
     Pre                => Valid_Input (Input)
                           and then Start_Pos <= Input'Length
                           and then Length <= Input'Length - Start_Pos;

   function No_Backslash
     (Input   : Byte_Array;
      From    : Byte_Count;
      To_Excl : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then From <= To_Excl
               and then To_Excl <= Input'Length;

   --  Pure Ghost specification: two valid JSON string slices decode to the
   --  exact same sequence of Unicode scalar values.
   function Strings_Decode_Equal
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count) return Boolean
   with
     Ghost,
     Global             => null,
     Subprogram_Variant => (Decreases => Len_A),
     Pre                => Valid_Input (Input)
                           and then Start_A <= Input'Length
                           and then Len_A <= Input'Length - Start_A
                           and then Start_B <= Input'Length
                           and then Len_B <= Input'Length - Start_B
                           and then Is_Valid_Json_String (Input, Start_A, Len_A)
                           and then Is_Valid_Json_String (Input, Start_B, Len_B);

   --  Pure Ghost specification: the strict RFC 3629 UTF-8 slice
   --  Output(Start_Out .. Start_Out + Len_Out - 1) decodes to the exact same
   --  sequence of Unicode scalar values as Input(Start_In .. Start_In + Len_In - 1).
   --  Completed in the package body so recursive axioms do not leak to callers.
   function Utf8_Matches_Json_String
     (Input     : Byte_Array;
      Start_In  : Byte_Count;
      Len_In    : Byte_Count;
      Output    : Byte_Array;
      Start_Out : Byte_Count;
      Len_Out   : Byte_Count) return Boolean
   with
     Ghost,
     Global             => null,
     Subprogram_Variant => (Decreases => Len_In),
     Pre                => Valid_Input (Input)
                           and then Valid_Input (Output)
                           and then Start_In <= Input'Length
                           and then Len_In <= Input'Length - Start_In
                           and then Start_Out <= Output'Length
                           and then Len_Out <= Output'Length - Start_Out
                           and then Is_Valid_Json_String (Input, Start_In, Len_In)
                           and then Utf8.Is_Valid_Utf8_Slice (Output, Start_Out, Len_Out);

   --  Scan a quoted JSON string starting at opening '"' Input(Pos).
   procedure Scan_String
     (Input       : Byte_Array;
      Pos         : Byte_Count;
      Inner_Start : out Byte_Count;
      Inner_Len   : out Byte_Count;
      Next_Pos    : out Byte_Count;
      Has_Escape  : out Boolean;
      Status      : out Status_Code)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Input (Pos) = 16#22#,
     Post   =>
       (if Status = Status_Ok then
          Inner_Start = Pos + 1
          and then Inner_Len <= Input'Length - Inner_Start
          and then Next_Pos = (Inner_Start + Inner_Len) + 1
          and then Next_Pos <= Input'Length
          and then Input (Inner_Start + Inner_Len) = 16#22#
          and then Is_Valid_Json_String (Input, Inner_Start, Inner_Len)
          and then (if not Has_Escape then
                      No_Backslash (Input, Inner_Start, Inner_Start + Inner_Len))
        else
          Status in Err_Invalid_String | Err_Invalid_Escape
                  | Err_Invalid_Surrogate | Err_Invalid_UTF8
          and then Next_Pos >= Pos
          and then Next_Pos <= Input'Length)
       and then
         (for all End_Q in Pos + 1 .. Input'Length - 1 =>
            (if Input (End_Q) = 16#22#
                and then Is_Valid_Json_String (Input, Pos + 1, End_Q - (Pos + 1))
             then
                Status = Status_Ok
                and then Inner_Start = Pos + 1
                and then Inner_Len = End_Q - (Pos + 1)
                and then Next_Pos = End_Q + 1));

   --  Zero-allocation decoded Unicode equality between two valid JSON string slices.
   --  Both the unescaped byte-compare fast path and the streaming decoder path are
   --  formally proved equivalent to `Strings_Decode_Equal`.
   function Json_Strings_Equal
     (Input     : Byte_Array;
      Start_A   : Byte_Count;
      Len_A     : Byte_Count;
      Has_Esc_A : Boolean;
      Start_B   : Byte_Count;
      Len_B     : Byte_Count;
      Has_Esc_B : Boolean) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_A <= Input'Length
               and then Len_A <= Input'Length - Start_A
               and then Start_B <= Input'Length
               and then Len_B <= Input'Length - Start_B
               and then Is_Valid_Json_String (Input, Start_A, Len_A)
               and then Is_Valid_Json_String (Input, Start_B, Len_B)
               and then (if not Has_Esc_A then
                           No_Backslash (Input, Start_A, Start_A + Len_A))
               and then (if not Has_Esc_B then
                           No_Backslash (Input, Start_B, Start_B + Len_B)),
     Post   => Json_Strings_Equal'Result =
                 Strings_Decode_Equal (Input, Start_A, Len_A, Start_B, Len_B);

   --  Deterministic FNV-1a-style 32-bit hash over decoded Unicode scalar values
   --  (mixes each decoded 32-bit Unicode scalar value directly rather than UTF-8
   --  bytes; not byte-oriented RFC 9923 FNV-1a). Proved congruent with
   --  `Strings_Decode_Equal` (equal decoded strings produce identical hashes
   --  regardless of \uXXXX / surrogate-pair representation).
   function Hash_Json_String
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Unsigned_32
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos
               and then Is_Valid_Json_String (Input, Start_Pos, Length);

   --  Congruence theorem: equal decoded JSON strings always have identical hashes.
   procedure Lemma_Equal_Strings_Same_Hash
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count)
   with
     Ghost,
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Start_A <= Input'Length
               and then Len_A <= Input'Length - Start_A
               and then Start_B <= Input'Length
               and then Len_B <= Input'Length - Start_B
               and then Is_Valid_Json_String (Input, Start_A, Len_A)
               and then Is_Valid_Json_String (Input, Start_B, Len_B)
               and then Strings_Decode_Equal (Input, Start_A, Len_A, Start_B, Len_B),
     Post   => Hash_Json_String (Input, Start_A, Len_A) =
               Hash_Json_String (Input, Start_B, Len_B);

   --  Equivalence relation properties of decoded JSON string equality.
   procedure Lemma_Strings_Equal_Reflexive
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Len_A),
     Pre                => Valid_Input (Input)
                           and then Start_A <= Input'Length
                           and then Len_A <= Input'Length - Start_A
                           and then Is_Valid_Json_String (Input, Start_A, Len_A),
     Post               => Strings_Decode_Equal (Input, Start_A, Len_A, Start_A, Len_A);

   procedure Lemma_Strings_Equal_Symmetric
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Len_A),
     Pre                => Valid_Input (Input)
                           and then Start_A <= Input'Length
                           and then Len_A <= Input'Length - Start_A
                           and then Start_B <= Input'Length
                           and then Len_B <= Input'Length - Start_B
                           and then Is_Valid_Json_String (Input, Start_A, Len_A)
                           and then Is_Valid_Json_String (Input, Start_B, Len_B)
                           and then Strings_Decode_Equal
                                      (Input, Start_A, Len_A, Start_B, Len_B),
     Post               => Strings_Decode_Equal
                             (Input   => Input,
                              Start_A => Start_B,
                              Len_A   => Len_B,
                              Start_B => Start_A,
                              Len_B   => Len_A);

   procedure Lemma_Strings_Equal_Transitive
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count;
      Start_C : Byte_Count;
      Len_C   : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Len_A),
     Pre                => Valid_Input (Input)
                           and then Start_A <= Input'Length
                           and then Len_A <= Input'Length - Start_A
                           and then Start_B <= Input'Length
                           and then Len_B <= Input'Length - Start_B
                           and then Start_C <= Input'Length
                           and then Len_C <= Input'Length - Start_C
                           and then Is_Valid_Json_String (Input, Start_A, Len_A)
                           and then Is_Valid_Json_String (Input, Start_B, Len_B)
                           and then Is_Valid_Json_String (Input, Start_C, Len_C)
                           and then Strings_Decode_Equal
                                      (Input, Start_A, Len_A, Start_B, Len_B)
                           and then Strings_Decode_Equal
                                      (Input, Start_B, Len_B, Start_C, Len_C),
     Post               => Strings_Decode_Equal
                             (Input, Start_A, Len_A, Start_C, Len_C);

   --  Unescape a JSON string inner slice into Out_Buf as strict RFC 3629 UTF-8.
   --  Proved:
   --    * Output length never exceeds input length (Out_Len <= Length).
   --    * Reverse validity: on success, Input(Start_Pos .. Start_Pos + Length - 1)
   --      is a valid RFC 8259 JSON string inner slice.
   --    * On success, Out_Buf(0 .. Out_Len - 1) is valid strict RFC 3629 UTF-8.
   --    * Semantic equivalence: on success, Out_Buf(0 .. Out_Len - 1) decodes to
   --      the exact same Unicode scalar sequence as the JSON string input.
   --    * Completeness: valid JSON string + Out_Buf'Length >= Length always succeeds.
   procedure Unescape_String
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Out_Buf   : out Byte_Array;
      Out_Len   : out Byte_Count;
      Status    : out Status_Code)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Out_Buf'First = 0
               and then Out_Buf'Length <= Max_Input_Size
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos,
     Post   => Out_Len <= Out_Buf'Length
               and then Out_Len <= Length
               and then
                 (if Status = Status_Ok then
                    Is_Valid_Json_String (Input, Start_Pos, Length)
                    and then Utf8.Is_Valid_Utf8_Slice (Out_Buf, 0, Out_Len)
                    and then Utf8_Matches_Json_String
                               (Input, Start_Pos, Length, Out_Buf, 0, Out_Len))
               and then
                 (if Is_Valid_Json_String (Input, Start_Pos, Length)
                    and then Out_Buf'Length >= Length
                  then Status = Status_Ok);

private

   function Is_Simple_Escape (B : Byte) return Boolean is
     (B = 16#22#
      or else B = 16#5C#
      or else B = 16#2F#
      or else B = 16#62#
      or else B = 16#66#
      or else B = 16#6E#
      or else B = 16#72#
      or else B = 16#74#);

   function Has_Four_Hex
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Boolean
   is
     (Pos <= Limit
      and then Limit - Pos >= 4
      and then Is_Hex_Digit (Input (Pos))
      and then Is_Hex_Digit (Input (Pos + 1))
      and then Is_Hex_Digit (Input (Pos + 2))
      and then Is_Hex_Digit (Input (Pos + 3)))
   with
     Pre => Valid_Input (Input) and then Limit <= Input'Length;

   function Decode_Hex4
     (Input : Byte_Array;
      Pos   : Byte_Count) return Unsigned_32
   is
     (Shift_Left (Hex_Value (Input (Pos)), 12)
      or Shift_Left (Hex_Value (Input (Pos + 1)), 8)
      or Shift_Left (Hex_Value (Input (Pos + 2)), 4)
      or Hex_Value (Input (Pos + 3)))
   with
     Pre  => Valid_Input (Input)
             and then Pos <= Input'Length
             and then Input'Length - Pos >= 4
             and then Has_Four_Hex (Input, Pos, Input'Length),
     Post => Decode_Hex4'Result <= 16#FFFF#;

   function Is_High_Surrogate (U : Unsigned_32) return Boolean is
     (U in 16#D800# .. 16#DBFF#);

   function Is_Low_Surrogate (U : Unsigned_32) return Boolean is
     (U in 16#DC00# .. 16#DFFF#);

   function Valid_Json_Char_Head
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Boolean
   is
     (Pos < Limit
      and then Input (Pos) >= 16#20#
      and then Input (Pos) /= 16#22#
      and then
        (if Input (Pos) = 16#5C# then
           Limit - Pos >= 2
           and then
             (Is_Simple_Escape (Input (Pos + 1))
              or else
                (Input (Pos + 1) = 16#75#
                 and then Has_Four_Hex (Input, Pos + 2, Limit)
                 and then not Is_Low_Surrogate (Decode_Hex4 (Input, Pos + 2))
                 and then
                   (if Is_High_Surrogate (Decode_Hex4 (Input, Pos + 2)) then
                      Limit - Pos >= 12
                      and then Input (Pos + 6) = 16#5C#
                      and then Input (Pos + 7) = 16#75#
                      and then Has_Four_Hex (Input, Pos + 8, Limit)
                      and then Is_Low_Surrogate (Decode_Hex4 (Input, Pos + 8))
                    else
                      True)))
         elsif Input (Pos) <= 16#7F# then
           True
         else
           Utf8.Valid_Utf8_Head (Input, Pos, Limit)))
   with
     Pre => Valid_Input (Input) and then Pos <= Limit and then Limit <= Input'Length;

   function Json_Char_Head_Width
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Positive
   is
     (if Input (Pos) = 16#5C# then
        (if Input (Pos + 1) = 16#75# then
           (if Is_High_Surrogate (Decode_Hex4 (Input, Pos + 2)) then 12 else 6)
         else
           2)
      elsif Input (Pos) <= 16#7F# then
        1
      else
        Utf8.Utf8_Head_Width (Input, Pos, Limit))
   with
     Pre  => Valid_Input (Input)
             and then Pos <= Limit
             and then Limit <= Input'Length
             and then Valid_Json_Char_Head (Input, Pos, Limit),
     Post => Json_Char_Head_Width'Result in 1 .. 12
             and then Limit - Pos >= Json_Char_Head_Width'Result;

   function Simple_Escape_CP (B : Byte) return Utf8.Code_Point is
     (case B is
        when 16#22# => 16#22#,
        when 16#5C# => 16#5C#,
        when 16#2F# => 16#2F#,
        when 16#62# => 16#08#,
        when 16#66# => 16#0C#,
        when 16#6E# => 16#0A#,
        when 16#72# => 16#0D#,
        when others => 16#09#)
   with
     Ghost,
     Pre  => Is_Simple_Escape (B),
     Post => Simple_Escape_CP'Result <= 16#7F#;

   function Json_Char_Head_CP
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Utf8.Code_Point
   is
     (if Input (Pos) = 16#5C# then
        (if Input (Pos + 1) = 16#75# then
           (if Is_High_Surrogate (Decode_Hex4 (Input, Pos + 2)) then
              (16#10000#
               + Shift_Left (Decode_Hex4 (Input, Pos + 2) - 16#D800#, 10))
              + (Decode_Hex4 (Input, Pos + 8) - 16#DC00#)
            else
              Decode_Hex4 (Input, Pos + 2))
         else
           Simple_Escape_CP (Input (Pos + 1)))
      elsif Input (Pos) <= 16#7F# then
        Unsigned_32 (Input (Pos))
      else
        Utf8.Decode_Head_CP (Input, Pos, Limit))
   with
     Ghost,
     Pre  => Valid_Input (Input)
             and then Pos <= Limit
             and then Limit <= Input'Length
             and then Valid_Json_Char_Head (Input, Pos, Limit),
     Post => Utf8.Is_Unicode_Scalar (Json_Char_Head_CP'Result)
             and then Utf8.Encoded_Length (Json_Char_Head_CP'Result) <=
                      Json_Char_Head_Width (Input, Pos, Limit);

   function Is_Valid_Json_String
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Boolean
   is
     (if Length = 0 then
        True
      else
        Valid_Json_Char_Head (Input, Start_Pos, Start_Pos + Length)
        and then
          Is_Valid_Json_String
            (Input,
             Start_Pos + Json_Char_Head_Width (Input, Start_Pos, Start_Pos + Length),
             Length - Json_Char_Head_Width (Input, Start_Pos, Start_Pos + Length)));

   function No_Backslash
     (Input   : Byte_Array;
      From    : Byte_Count;
      To_Excl : Byte_Count) return Boolean
   is
     (for all K in From .. To_Excl - 1 => Input (K) /= 16#5C#);

   function Strings_Decode_Equal
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count) return Boolean
   is
     (if Len_A = 0 then
        Len_B = 0
      elsif Len_B = 0 then
        False
      else
        Json_Char_Head_CP (Input, Start_A, Start_A + Len_A) =
          Json_Char_Head_CP (Input, Start_B, Start_B + Len_B)
        and then
          Strings_Decode_Equal
            (Input,
             Start_A + Json_Char_Head_Width (Input, Start_A, Start_A + Len_A),
             Len_A - Json_Char_Head_Width (Input, Start_A, Start_A + Len_A),
             Start_B + Json_Char_Head_Width (Input, Start_B, Start_B + Len_B),
             Len_B - Json_Char_Head_Width (Input, Start_B, Start_B + Len_B)));

   Fnv_Offset_Basis : constant Unsigned_32 := 16#811C_9DC5#;
   Fnv_Prime        : constant Unsigned_32 := 16#0100_0193#;

   function Mix_CP (H : Unsigned_32; CP : Utf8.Code_Point) return Unsigned_32 is
     ((H xor CP) * Fnv_Prime);

   function Spec_Hash_From
     (H         : Unsigned_32;
      Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Unsigned_32
   is
     (if Length = 0 then
        H
      else
        Spec_Hash_From
          (Mix_CP (H, Json_Char_Head_CP (Input, Start_Pos, Start_Pos + Length)),
           Input,
           Start_Pos + Json_Char_Head_Width (Input, Start_Pos, Start_Pos + Length),
           Length - Json_Char_Head_Width (Input, Start_Pos, Start_Pos + Length)))
   with
     Ghost,
     Subprogram_Variant => (Decreases => Length),
     Pre => Valid_Input (Input)
            and then Start_Pos <= Input'Length
            and then Length <= Input'Length - Start_Pos
            and then Is_Valid_Json_String (Input, Start_Pos, Length);

   procedure Step_Json_Char
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Limit    : Byte_Count;
      CP       : out Utf8.Code_Point;
      Next_Pos : out Byte_Count;
      Status   : out Status_Code)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Limit
               and then Limit <= Input'Length,
     Post   =>
       (Status = Status_Ok) = Valid_Json_Char_Head (Input, Pos, Limit)
       and then
         (if Status = Status_Ok then
            Next_Pos = Pos + Json_Char_Head_Width (Input, Pos, Limit)
            and then Next_Pos > Pos
            and then Next_Pos <= Limit
            and then CP = Json_Char_Head_CP (Input, Pos, Limit)
            and then Utf8.Is_Unicode_Scalar (CP)
            and then Utf8.Encoded_Length (CP) <= Next_Pos - Pos
          else
            Status in Err_Invalid_String | Err_Invalid_Escape
                    | Err_Invalid_Surrogate | Err_Invalid_UTF8
            and then Next_Pos >= Pos
            and then Next_Pos <= Limit
            and then CP = 0);

end Spark_Json.Strings;
