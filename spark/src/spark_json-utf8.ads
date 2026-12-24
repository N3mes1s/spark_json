pragma SPARK_Mode (On);

package Spark_Json.Utf8
  with Pure, No_Elaboration_Code_All
is
   subtype Code_Point is Unsigned_32 range 0 .. 16#10_FFFF#;

   function Is_Unicode_Scalar (CP : Unsigned_32) return Boolean is
     (CP <= 16#10_FFFF# and then not (CP in 16#D800# .. 16#DFFF#));

   function Is_Cont_Byte (B : Byte) return Boolean is
     (B in 16#80# .. 16#BF#);

   function Encoded_Length (CP : Code_Point) return Positive is
     (if CP <= 16#7F# then 1
      elsif CP <= 16#7FF# then 2
      elsif CP <= 16#FFFF# then 3
      else 4)
   with
     Post => Encoded_Length'Result in 1 .. 4;

   --  Specification predicate: true iff Input(Pos .. Limit - 1) begins with a
   --  strict RFC 3629 UTF-8 sequence (no overlongs, no UTF-16 surrogates, <= U+10FFFF).
   function Valid_Utf8_Head
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Boolean
   is
     (Pos < Limit
      and then
        (Input (Pos) <= 16#7F#
         or else
           (Input (Pos) in 16#C2# .. 16#DF#
            and then Limit - Pos >= 2
            and then Is_Cont_Byte (Input (Pos + 1)))
         or else
           (Input (Pos) = 16#E0#
            and then Limit - Pos >= 3
            and then Input (Pos + 1) in 16#A0# .. 16#BF#
            and then Is_Cont_Byte (Input (Pos + 2)))
         or else
           (Input (Pos) in 16#E1# .. 16#EC#
            and then Limit - Pos >= 3
            and then Is_Cont_Byte (Input (Pos + 1))
            and then Is_Cont_Byte (Input (Pos + 2)))
         or else
           (Input (Pos) = 16#ED#
            and then Limit - Pos >= 3
            and then Input (Pos + 1) in 16#80# .. 16#9F#
            and then Is_Cont_Byte (Input (Pos + 2)))
         or else
           (Input (Pos) in 16#EE# .. 16#EF#
            and then Limit - Pos >= 3
            and then Is_Cont_Byte (Input (Pos + 1))
            and then Is_Cont_Byte (Input (Pos + 2)))
         or else
           (Input (Pos) = 16#F0#
            and then Limit - Pos >= 4
            and then Input (Pos + 1) in 16#90# .. 16#BF#
            and then Is_Cont_Byte (Input (Pos + 2))
            and then Is_Cont_Byte (Input (Pos + 3)))
         or else
           (Input (Pos) in 16#F1# .. 16#F3#
            and then Limit - Pos >= 4
            and then Is_Cont_Byte (Input (Pos + 1))
            and then Is_Cont_Byte (Input (Pos + 2))
            and then Is_Cont_Byte (Input (Pos + 3)))
         or else
           (Input (Pos) = 16#F4#
            and then Limit - Pos >= 4
            and then Input (Pos + 1) in 16#80# .. 16#8F#
            and then Is_Cont_Byte (Input (Pos + 2))
            and then Is_Cont_Byte (Input (Pos + 3)))))
   with
     Pre => Valid_Input (Input) and then Pos <= Limit and then Limit <= Input'Length;

   function Utf8_Head_Width
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Positive
   is
     (if Input (Pos) <= 16#7F# then 1
      elsif Input (Pos) in 16#C2# .. 16#DF# then 2
      elsif Input (Pos) in 16#E0# .. 16#EF# then 3
      else 4)
   with
     Pre  => Valid_Input (Input)
             and then Pos <= Limit
             and then Limit <= Input'Length
             and then Valid_Utf8_Head (Input, Pos, Limit),
     Post => Utf8_Head_Width'Result in 1 .. 4
             and then Limit - Pos >= Utf8_Head_Width'Result;

   --  Pure functional specification of the Unicode scalar decoded from a valid UTF-8 head.
   function Decode_Head_CP
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Limit : Byte_Count) return Code_Point
   is
     (if Input (Pos) <= 16#7F# then
        Unsigned_32 (Input (Pos))
      elsif Input (Pos) in 16#C2# .. 16#DF# then
        Shift_Left (Unsigned_32 (Input (Pos) and 16#1F#), 6)
        or Unsigned_32 (Input (Pos + 1) and 16#3F#)
      elsif Input (Pos) in 16#E0# .. 16#EF# then
        Shift_Left (Unsigned_32 (Input (Pos) and 16#0F#), 12)
        or Shift_Left (Unsigned_32 (Input (Pos + 1) and 16#3F#), 6)
        or Unsigned_32 (Input (Pos + 2) and 16#3F#)
      else
        Shift_Left (Unsigned_32 (Input (Pos) and 16#07#), 18)
        or Shift_Left (Unsigned_32 (Input (Pos + 1) and 16#3F#), 12)
        or Shift_Left (Unsigned_32 (Input (Pos + 2) and 16#3F#), 6)
        or Unsigned_32 (Input (Pos + 3) and 16#3F#))
   with
     Ghost,
     Pre  => Valid_Input (Input)
             and then Pos <= Limit
             and then Limit <= Input'Length
             and then Valid_Utf8_Head (Input, Pos, Limit),
     Post => Is_Unicode_Scalar (Decode_Head_CP'Result)
             and then Encoded_Length (Decode_Head_CP'Result) =
                      Utf8_Head_Width (Input, Pos, Limit);

   --  Recursive Ghost predicate: entire slice Input(Start_Pos .. Start_Pos + Length - 1)
   --  is valid strict RFC 3629 UTF-8.
   function Is_Valid_Utf8_Slice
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

   procedure Lemma_Append_Valid_Utf8
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Mid       : Byte_Count;
      Next      : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Mid - Start_Pos),
     Pre                => Valid_Input (Input)
                           and then Start_Pos <= Mid
                           and then Mid < Next
                           and then Next <= Input'Length
                           and then Is_Valid_Utf8_Slice (Input, Start_Pos, Mid - Start_Pos)
                           and then Valid_Utf8_Head (Input, Mid, Next)
                           and then Mid + Utf8_Head_Width (Input, Mid, Next) = Next,
     Post               => Is_Valid_Utf8_Slice (Input, Start_Pos, Next - Start_Pos);

   procedure Lemma_Utf8_Slice_Frame
     (Buf_Old   : Byte_Array;
      Buf_New   : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Length),
     Pre                => Valid_Input (Buf_Old)
                           and then Valid_Input (Buf_New)
                           and then Start_Pos <= Buf_Old'Length
                           and then Length <= Buf_Old'Length - Start_Pos
                           and then Start_Pos <= Buf_New'Length
                           and then Length <= Buf_New'Length - Start_Pos
                           and then
                             (for all K in Start_Pos .. (Start_Pos + Length) - 1 =>
                                Buf_New (K) = Buf_Old (K))
                           and then Is_Valid_Utf8_Slice (Buf_Old, Start_Pos, Length),
     Post               => Is_Valid_Utf8_Slice (Buf_New, Start_Pos, Length);

   --  Canonical RFC 3629 injectivity theorem: two valid UTF-8 sequences decode to
   --  the same Unicode scalar value iff they have identical width and identical bytes.
   procedure Lemma_Utf8_Decode_Injective
     (Input : Byte_Array;
      P1    : Byte_Count;
      L1    : Byte_Count;
      P2    : Byte_Count;
      L2    : Byte_Count)
   with
     Ghost,
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then P1 <= L1 and then L1 <= Input'Length
               and then P2 <= L2 and then L2 <= Input'Length
               and then Valid_Utf8_Head (Input, P1, L1)
               and then Valid_Utf8_Head (Input, P2, L2)
               and then Decode_Head_CP (Input, P1, L1) = Decode_Head_CP (Input, P2, L2),
     Post   => Utf8_Head_Width (Input, P1, L1) = Utf8_Head_Width (Input, P2, L2)
               and then
                 (for all K in 0 .. Utf8_Head_Width (Input, P1, L1) - 1 =>
                    Input (P1 + K) = Input (P2 + K));

   procedure Decode_One
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Limit    : Byte_Count;
      CP       : out Code_Point;
      Next_Pos : out Byte_Count;
      Valid    : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Limit
               and then Limit <= Input'Length,
     Post   => Valid = Valid_Utf8_Head (Input, Pos, Limit)
               and then
                 (if Valid then
                    Next_Pos = Pos + Utf8_Head_Width (Input, Pos, Limit)
                    and then Next_Pos > Pos
                    and then Next_Pos <= Limit
                    and then CP = Decode_Head_CP (Input, Pos, Limit)
                    and then Is_Unicode_Scalar (CP)
                    and then Encoded_Length (CP) = Next_Pos - Pos
                  else
                    Next_Pos = Pos and then CP = 0);

   --  Round-trip proved UTF-8 encoder: Decode_Head_CP(Encode_One(CP)) = CP.
   procedure Encode_One
     (CP      : Code_Point;
      Out_Buf : in out Byte_Array;
      Out_Pos : in out Byte_Count;
      Ok      : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Out_Buf)
               and then Out_Pos <= Out_Buf'Length
               and then Is_Unicode_Scalar (CP),
     Post   =>
       (for all K in 0 .. Out_Pos'Old - 1 => Out_Buf (K) = Out_Buf'Old (K))
       and then
         (if Out_Buf'Length - Out_Pos'Old >= Encoded_Length (CP) then
            Ok
            and then Out_Pos = Out_Pos'Old + Encoded_Length (CP)
            and then Valid_Utf8_Head (Out_Buf, Out_Pos'Old, Out_Pos)
            and then Utf8_Head_Width (Out_Buf, Out_Pos'Old, Out_Pos) = Encoded_Length (CP)
            and then Decode_Head_CP (Out_Buf, Out_Pos'Old, Out_Pos) = CP
          else
            not Ok and then Out_Pos = Out_Pos'Old);

private

   function Is_Valid_Utf8_Slice
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Boolean
   is
     (if Length = 0 then
        True
      else
        Valid_Utf8_Head (Input, Start_Pos, Start_Pos + Length)
        and then
          Is_Valid_Utf8_Slice
            (Input,
             Start_Pos + Utf8_Head_Width (Input, Start_Pos, Start_Pos + Length),
             Length - Utf8_Head_Width (Input, Start_Pos, Start_Pos + Length)));

end Spark_Json.Utf8;
