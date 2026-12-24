pragma SPARK_Mode (On);

package body Spark_Json.Strings is

   function Utf8_Matches_Json_String
     (Input     : Byte_Array;
      Start_In  : Byte_Count;
      Len_In    : Byte_Count;
      Output    : Byte_Array;
      Start_Out : Byte_Count;
      Len_Out   : Byte_Count) return Boolean
   is
     (if Len_In = 0 then
        Len_Out = 0
      elsif Len_Out = 0 then
        False
      else
        Json_Char_Head_CP (Input, Start_In, Start_In + Len_In) =
          Utf8.Decode_Head_CP (Output, Start_Out, Start_Out + Len_Out)
        and then
          Utf8_Matches_Json_String
            (Input,
             Start_In + Json_Char_Head_Width (Input, Start_In, Start_In + Len_In),
             Len_In - Json_Char_Head_Width (Input, Start_In, Start_In + Len_In),
             Output,
             Start_Out + Utf8.Utf8_Head_Width (Output, Start_Out, Start_Out + Len_Out),
             Len_Out - Utf8.Utf8_Head_Width (Output, Start_Out, Start_Out + Len_Out)));

   procedure Lemma_Extend_Head_Limit
     (Input  : Byte_Array;
      Pos    : Byte_Count;
      Limit1 : Byte_Count;
      Limit2 : Byte_Count)
   with
     Ghost,
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Limit1
               and then Limit1 <= Limit2
               and then Limit2 <= Input'Length
               and then Valid_Json_Char_Head (Input, Pos, Limit1),
     Post   => Valid_Json_Char_Head (Input, Pos, Limit2)
               and then Json_Char_Head_Width (Input, Pos, Limit2) =
                        Json_Char_Head_Width (Input, Pos, Limit1)
               and then Json_Char_Head_CP (Input, Pos, Limit2) =
                        Json_Char_Head_CP (Input, Pos, Limit1)
   is
   begin
      null;
   end Lemma_Extend_Head_Limit;

   procedure Lemma_Extend_Utf8_Limit
     (Output : Byte_Array;
      Pos    : Byte_Count;
      Limit1 : Byte_Count;
      Limit2 : Byte_Count)
   with
     Ghost,
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Output)
               and then Pos < Limit1
               and then Limit1 <= Limit2
               and then Limit2 <= Output'Length
               and then Utf8.Valid_Utf8_Head (Output, Pos, Limit1),
     Post   => Utf8.Valid_Utf8_Head (Output, Pos, Limit2)
               and then Utf8.Utf8_Head_Width (Output, Pos, Limit2) =
                        Utf8.Utf8_Head_Width (Output, Pos, Limit1)
               and then Utf8.Decode_Head_CP (Output, Pos, Limit2) =
                        Utf8.Decode_Head_CP (Output, Pos, Limit1)
   is
   begin
      null;
   end Lemma_Extend_Utf8_Limit;

   procedure Lemma_Append_Valid_Char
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
                           and then Is_Valid_Json_String (Input, Start_Pos, Mid - Start_Pos)
                           and then Valid_Json_Char_Head (Input, Mid, Next)
                           and then Mid + Json_Char_Head_Width (Input, Mid, Next) = Next,
     Post               => Is_Valid_Json_String (Input, Start_Pos, Next - Start_Pos)
   is
      W : Positive;
   begin
      if Start_Pos = Mid then
         pragma Assert (Is_Valid_Json_String (Input, Next, 0));
      else
         W := Json_Char_Head_Width (Input, Start_Pos, Mid);
         Lemma_Extend_Head_Limit (Input, Start_Pos, Mid, Next);
         Lemma_Append_Valid_Char (Input, Start_Pos + W, Mid, Next);
      end if;
   end Lemma_Append_Valid_Char;

   procedure Lemma_Utf8_Matches_Frame
     (Input     : Byte_Array;
      Start_In  : Byte_Count;
      Len_In    : Byte_Count;
      Out_Old   : Byte_Array;
      Out_New   : Byte_Array;
      Start_Out : Byte_Count;
      Len_Out   : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Len_In),
     Pre                => Valid_Input (Input)
                           and then Valid_Input (Out_Old)
                           and then Valid_Input (Out_New)
                           and then Start_In <= Input'Length
                           and then Len_In <= Input'Length - Start_In
                           and then Start_Out <= Out_Old'Length
                           and then Len_Out <= Out_Old'Length - Start_Out
                           and then Start_Out <= Out_New'Length
                           and then Len_Out <= Out_New'Length - Start_Out
                           and then Is_Valid_Json_String (Input, Start_In, Len_In)
                           and then Utf8.Is_Valid_Utf8_Slice (Out_Old, Start_Out, Len_Out)
                           and then Utf8.Is_Valid_Utf8_Slice (Out_New, Start_Out, Len_Out)
                           and then
                             (for all K in Start_Out .. (Start_Out + Len_Out) - 1 =>
                                Out_New (K) = Out_Old (K))
                           and then Utf8_Matches_Json_String
                                      (Input, Start_In, Len_In,
                                       Out_Old, Start_Out, Len_Out),
     Post               => Utf8_Matches_Json_String
                             (Input, Start_In, Len_In,
                              Out_New, Start_Out, Len_Out)
   is
      W_In  : Positive;
      W_Out : Positive;
   begin
      if Len_In > 0 then
         W_In  := Json_Char_Head_Width (Input, Start_In, Start_In + Len_In);
         W_Out := Utf8.Utf8_Head_Width (Out_Old, Start_Out, Start_Out + Len_Out);
         pragma Assert
           (Utf8.Utf8_Head_Width (Out_New, Start_Out, Start_Out + Len_Out) = W_Out);
         pragma Assert
           (Utf8.Decode_Head_CP (Out_New, Start_Out, Start_Out + Len_Out) =
            Utf8.Decode_Head_CP (Out_Old, Start_Out, Start_Out + Len_Out));
         Lemma_Utf8_Matches_Frame
           (Input, Start_In + W_In, Len_In - W_In,
            Out_Old, Out_New, Start_Out + W_Out, Len_Out - W_Out);
      end if;
   end Lemma_Utf8_Matches_Frame;

   procedure Lemma_Append_Utf8_Matches
     (Input     : Byte_Array;
      Start_In  : Byte_Count;
      Mid_In    : Byte_Count;
      Next_In   : Byte_Count;
      Output    : Byte_Array;
      Start_Out : Byte_Count;
      Mid_Out   : Byte_Count;
      Next_Out  : Byte_Count)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Mid_In - Start_In),
     Pre                => Valid_Input (Input)
                           and then Valid_Input (Output)
                           and then Start_In <= Mid_In
                           and then Mid_In < Next_In
                           and then Next_In <= Input'Length
                           and then Start_Out <= Mid_Out
                           and then Mid_Out < Next_Out
                           and then Next_Out <= Output'Length
                           and then Is_Valid_Json_String (Input, Start_In, Mid_In - Start_In)
                           and then Is_Valid_Json_String (Input, Start_In, Next_In - Start_In)
                           and then Valid_Json_Char_Head (Input, Mid_In, Next_In)
                           and then Mid_In + Json_Char_Head_Width (Input, Mid_In, Next_In) =
                                    Next_In
                           and then Utf8.Is_Valid_Utf8_Slice
                                      (Output, Start_Out, Mid_Out - Start_Out)
                           and then Utf8.Is_Valid_Utf8_Slice
                                      (Output, Start_Out, Next_Out - Start_Out)
                           and then Utf8.Valid_Utf8_Head (Output, Mid_Out, Next_Out)
                           and then Mid_Out + Utf8.Utf8_Head_Width (Output, Mid_Out, Next_Out) =
                                    Next_Out
                           and then Utf8_Matches_Json_String
                                      (Input, Start_In, Mid_In - Start_In,
                                       Output, Start_Out, Mid_Out - Start_Out)
                           and then Json_Char_Head_CP (Input, Mid_In, Next_In) =
                                    Utf8.Decode_Head_CP (Output, Mid_Out, Next_Out),
     Post               => Utf8_Matches_Json_String
                             (Input, Start_In, Next_In - Start_In,
                              Output, Start_Out, Next_Out - Start_Out)
   is
      W_In  : Positive;
      W_Out : Positive;
   begin
      if Start_In = Mid_In then
         pragma Assert (Start_Out = Mid_Out);
         pragma Assert (Utf8_Matches_Json_String (Input, Next_In, 0, Output, Next_Out, 0));
      else
         pragma Assert (Start_Out < Mid_Out);
         W_In  := Json_Char_Head_Width (Input, Start_In, Mid_In);
         W_Out := Utf8.Utf8_Head_Width (Output, Start_Out, Mid_Out);
         Lemma_Extend_Head_Limit (Input, Start_In, Mid_In, Next_In);
         Lemma_Extend_Utf8_Limit (Output, Start_Out, Mid_Out, Next_Out);
         Lemma_Append_Utf8_Matches
           (Input, Start_In + W_In, Mid_In, Next_In,
            Output, Start_Out + W_Out, Mid_Out, Next_Out);
      end if;
   end Lemma_Append_Utf8_Matches;

   --  Proves that for two unescaped valid JSON strings, raw byte equality is
   --  mathematically equivalent to decoded Unicode scalar equality (via RFC 3629
   --  UTF-8 injectivity).
   procedure Lemma_Unescaped_Bytes_Iff_Decode_Equal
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
                           and then No_Backslash (Input, Start_A, Start_A + Len_A)
                           and then No_Backslash (Input, Start_B, Start_B + Len_B),
     Post               =>
       Strings_Decode_Equal (Input, Start_A, Len_A, Start_B, Len_B) =
         (Len_A = Len_B
          and then (for all K in 0 .. Len_A - 1 =>
                      Input (Start_A + K) = Input (Start_B + K)))
   is
      WA, WB : Positive;
   begin
      if Len_A = 0 or else Len_B = 0 then
         return;
      end if;

      pragma Assert (Input (Start_A) /= 16#5C#);
      pragma Assert (Input (Start_B) /= 16#5C#);
      pragma Assert (Utf8.Valid_Utf8_Head (Input, Start_A, Start_A + Len_A));
      pragma Assert (Utf8.Valid_Utf8_Head (Input, Start_B, Start_B + Len_B));

      WA := Json_Char_Head_Width (Input, Start_A, Start_A + Len_A);
      WB := Json_Char_Head_Width (Input, Start_B, Start_B + Len_B);
      pragma Assert (WA = Utf8.Utf8_Head_Width (Input, Start_A, Start_A + Len_A));
      pragma Assert (WB = Utf8.Utf8_Head_Width (Input, Start_B, Start_B + Len_B));

      if Json_Char_Head_CP (Input, Start_A, Start_A + Len_A) =
         Json_Char_Head_CP (Input, Start_B, Start_B + Len_B)
      then
         Utf8.Lemma_Utf8_Decode_Injective
           (Input, Start_A, Start_A + Len_A, Start_B, Start_B + Len_B);
         pragma Assert (WA = WB);
         pragma Assert
           (for all K in 0 .. WA - 1 => Input (Start_A + K) = Input (Start_B + K));

         Lemma_Unescaped_Bytes_Iff_Decode_Equal
           (Input, Start_A + WA, Len_A - WA, Start_B + WB, Len_B - WB);

         if Strings_Decode_Equal
              (Input, Start_A + WA, Len_A - WA, Start_B + WB, Len_B - WB)
         then
            pragma Assert (Len_A = Len_B);
            pragma Assert
              (for all K in 0 .. Len_A - 1 =>
                 (if K < WA then Input (Start_A + K) = Input (Start_B + K)
                  else Input ((Start_A + WA) + (K - WA)) =
                       Input ((Start_B + WB) + (K - WA))));
         elsif Len_A = Len_B
           and then (for all K in 0 .. Len_A - 1 =>
                       Input (Start_A + K) = Input (Start_B + K))
         then
            pragma Assert
              (for all K in 0 .. (Len_A - WA) - 1 =>
                 Input (Start_A + (WA + K)) = Input (Start_B + (WB + K)));
         end if;
      else
         if Len_A = Len_B
           and then (for all K in 0 .. Len_A - 1 =>
                       Input (Start_A + K) = Input (Start_B + K))
         then
            pragma Assert (Input (Start_A + 0) = Input (Start_B + 0));
            pragma Assert (WA = WB);
            pragma Assert
              (for all K in 0 .. WA - 1 => Input (Start_A + K) = Input (Start_B + K));
            if WA >= 2 then
               pragma Assert (Input (Start_A + 1) = Input (Start_B + 1));
            end if;
            if WA >= 3 then
               pragma Assert (Input (Start_A + 2) = Input (Start_B + 2));
            end if;
            if WA >= 4 then
               pragma Assert (Input (Start_A + 3) = Input (Start_B + 3));
            end if;
            pragma Assert
              (Utf8.Decode_Head_CP (Input, Start_A, Start_A + Len_A) =
               Utf8.Decode_Head_CP (Input, Start_B, Start_B + Len_B));
         end if;
      end if;
   end Lemma_Unescaped_Bytes_Iff_Decode_Equal;

   procedure Lemma_Spec_Hash_Congruent
     (H       : Unsigned_32;
      Input   : Byte_Array;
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
     Post               =>
       Spec_Hash_From (H, Input, Start_A, Len_A) =
       Spec_Hash_From (H, Input, Start_B, Len_B)
   is
      WA, WB : Positive;
      Next_H : Unsigned_32;
   begin
      if Len_A > 0 then
         WA     := Json_Char_Head_Width (Input, Start_A, Start_A + Len_A);
         WB     := Json_Char_Head_Width (Input, Start_B, Start_B + Len_B);
         Next_H := Mix_CP (H, Json_Char_Head_CP (Input, Start_A, Start_A + Len_A));
         pragma Assert
           (Json_Char_Head_CP (Input, Start_A, Start_A + Len_A) =
            Json_Char_Head_CP (Input, Start_B, Start_B + Len_B));
         pragma Assert
           (Next_H = Mix_CP (H, Json_Char_Head_CP (Input, Start_B, Start_B + Len_B)));
         Lemma_Spec_Hash_Congruent
           (Next_H, Input, Start_A + WA, Len_A - WA, Start_B + WB, Len_B - WB);
         pragma Assert
           (Spec_Hash_From (H, Input, Start_A, Len_A) =
            Spec_Hash_From (Next_H, Input, Start_A + WA, Len_A - WA));
         pragma Assert
           (Spec_Hash_From (H, Input, Start_B, Len_B) =
            Spec_Hash_From (Next_H, Input, Start_B + WB, Len_B - WB));
      end if;
   end Lemma_Spec_Hash_Congruent;

   procedure Lemma_Strings_Equal_Reflexive
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count)
   is
      W : Positive;
   begin
      if Len_A > 0 then
         W := Json_Char_Head_Width (Input, Start_A, Start_A + Len_A);
         Lemma_Strings_Equal_Reflexive (Input, Start_A + W, Len_A - W);
      end if;
   end Lemma_Strings_Equal_Reflexive;

   procedure Lemma_Strings_Equal_Symmetric
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count)
   is
      WA, WB : Positive;
   begin
      if Len_A > 0 then
         WA := Json_Char_Head_Width (Input, Start_A, Start_A + Len_A);
         WB := Json_Char_Head_Width (Input, Start_B, Start_B + Len_B);
         Lemma_Strings_Equal_Symmetric
           (Input, Start_A + WA, Len_A - WA, Start_B + WB, Len_B - WB);
      end if;
   end Lemma_Strings_Equal_Symmetric;

   procedure Lemma_Strings_Equal_Transitive
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count;
      Start_C : Byte_Count;
      Len_C   : Byte_Count)
   is
      WA, WB, WC : Positive;
   begin
      if Len_A > 0 then
         WA := Json_Char_Head_Width (Input, Start_A, Start_A + Len_A);
         WB := Json_Char_Head_Width (Input, Start_B, Start_B + Len_B);
         WC := Json_Char_Head_Width (Input, Start_C, Start_C + Len_C);
         Lemma_Strings_Equal_Transitive
           (Input,
            Start_A + WA, Len_A - WA,
            Start_B + WB, Len_B - WB,
            Start_C + WC, Len_C - WC);
      end if;
   end Lemma_Strings_Equal_Transitive;

   procedure Step_Json_Char
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Limit    : Byte_Count;
      CP       : out Utf8.Code_Point;
      Next_Pos : out Byte_Count;
      Status   : out Status_Code)
   is
      B      : constant Byte := Input (Pos);
      Esc    : Byte;
      U1, U2 : Unsigned_32;
      Valid  : Boolean;
   begin
      CP       := 0;
      Next_Pos := Pos;
      Status   := Err_Invalid_String;

      if B < 16#20# or else B = 16#22# then
         return;
      end if;

      if B = 16#5C# then
         if Limit - Pos < 2 then
            Status := Err_Invalid_Escape;
            return;
         end if;

         Esc := Input (Pos + 1);
         case Esc is
            when 16#22# => CP := 16#22#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#5C# => CP := 16#5C#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#2F# => CP := 16#2F#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#62# => CP := 16#08#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#66# => CP := 16#0C#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#6E# => CP := 16#0A#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#72# => CP := 16#0D#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#74# => CP := 16#09#; Next_Pos := Pos + 2; Status := Status_Ok; return;
            when 16#75# =>
               if not Has_Four_Hex (Input, Pos + 2, Limit) then
                  Status := Err_Invalid_Escape;
                  return;
               end if;
               U1 := Decode_Hex4 (Input, Pos + 2);
               if Is_Low_Surrogate (U1) then
                  Status := Err_Invalid_Surrogate;
                  return;
               elsif Is_High_Surrogate (U1) then
                  if Limit - Pos < 12
                    or else Input (Pos + 6) /= 16#5C#
                    or else Input (Pos + 7) /= 16#75#
                    or else not Has_Four_Hex (Input, Pos + 8, Limit)
                  then
                     Status := Err_Invalid_Surrogate;
                     return;
                  end if;
                  U2 := Decode_Hex4 (Input, Pos + 8);
                  if not Is_Low_Surrogate (U2) then
                     Status := Err_Invalid_Surrogate;
                     return;
                  end if;
                  CP := (16#10000#
                         + Shift_Left (U1 - 16#D800#, 10))
                        + (U2 - 16#DC00#);
                  Next_Pos := Pos + 12;
                  Status   := Status_Ok;
                  return;
               else
                  CP       := U1;
                  Next_Pos := Pos + 6;
                  Status   := Status_Ok;
                  return;
               end if;
            when others =>
               Status := Err_Invalid_Escape;
               return;
         end case;
      end if;

      if B <= 16#7F# then
         CP       := Unsigned_32 (B);
         Next_Pos := Pos + 1;
         Status   := Status_Ok;
         return;
      end if;

      Utf8.Decode_One (Input, Pos, Limit, CP, Next_Pos, Valid);
      if Valid then
         Status := Status_Ok;
      else
         Status := Err_Invalid_UTF8;
      end if;
   end Step_Json_Char;

   function Prove_Scan_Head_Extends
     (Input : Byte_Array;
      I     : Byte_Count;
      End_Q : Byte_Count;
      Limit : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then I < End_Q
               and then End_Q < Limit
               and then Limit <= Input'Length
               and then Is_Valid_Json_String (Input, I, End_Q - I),
     Post   => Prove_Scan_Head_Extends'Result
               and then Valid_Json_Char_Head (Input, I, Limit)
               and then Json_Char_Head_Width (Input, I, Limit) =
                        Json_Char_Head_Width (Input, I, End_Q)
               and then I + Json_Char_Head_Width (Input, I, Limit) <= End_Q
               and then Is_Valid_Json_String
                          (Input,
                           I + Json_Char_Head_Width (Input, I, Limit),
                           End_Q - (I + Json_Char_Head_Width (Input, I, Limit)))
   is
   begin
      Lemma_Extend_Head_Limit (Input, I, End_Q, Limit);
      return True;
   end Prove_Scan_Head_Extends;

   procedure Scan_String
     (Input       : Byte_Array;
      Pos         : Byte_Count;
      Inner_Start : out Byte_Count;
      Inner_Len   : out Byte_Count;
      Next_Pos    : out Byte_Count;
      Has_Escape  : out Boolean;
      Status      : out Status_Code)
   is
      Limit    : constant Byte_Count := Input'Length;
      Start_I  : constant Byte_Count := Pos + 1;
      I        : Byte_Count := Start_I;
      Step_CP  : Utf8.Code_Point;
      Step_Nxt : Byte_Count;
      Step_St  : Status_Code;
      Esc_Seen : Boolean := False;
   begin
      Inner_Start := Start_I;
      Inner_Len   := 0;
      Has_Escape  := False;

      while I < Limit loop
         if Input (I) = 16#22# then
            Inner_Start := Start_I;
            Inner_Len   := I - Start_I;
            Next_Pos    := I + 1;
            Has_Escape  := Esc_Seen;
            Status      := Status_Ok;
            return;
         end if;

         if Input (I) = 16#5C# then
            Esc_Seen := True;
         end if;

         Step_Json_Char (Input, I, Limit, Step_CP, Step_Nxt, Step_St);
         if Step_St /= Status_Ok then
            pragma Assert
              (for all End_Q in Start_I .. Limit - 1 =>
                 (if Input (End_Q) = 16#22#
                     and then Is_Valid_Json_String (Input, Start_I, End_Q - Start_I)
                  then
                     Prove_Scan_Head_Extends (Input, I, End_Q, Limit)));
            Next_Pos := I;
            Status   := Step_St;
            return;
         end if;

         pragma Assert (Utf8.Is_Unicode_Scalar (Step_CP));
         pragma Assert (Valid_Json_Char_Head (Input, I, Step_Nxt));
         pragma Assert (I + Json_Char_Head_Width (Input, I, Step_Nxt) = Step_Nxt);
         Lemma_Append_Valid_Char (Input, Start_I, I, Step_Nxt);
         if not Esc_Seen then
            pragma Assert (Input (I) /= 16#5C#);
            pragma Assert
              (for all K in I .. Step_Nxt - 1 => Input (K) /= 16#5C#);
         end if;
         pragma Assert
           (for all End_Q in Start_I .. Limit - 1 =>
              (if Input (End_Q) = 16#22#
                  and then Is_Valid_Json_String (Input, Start_I, End_Q - Start_I)
               then
                  Prove_Scan_Head_Extends (Input, I, End_Q, Limit)));

         I := Step_Nxt;

         pragma Loop_Invariant (I >= Start_I and then I <= Limit);
         pragma Loop_Invariant (Is_Valid_Json_String (Input, Start_I, I - Start_I));
         pragma Loop_Invariant
           (if not Esc_Seen then No_Backslash (Input, Start_I, I));
         pragma Loop_Invariant
           (for all End_Q in Start_I .. Limit - 1 =>
              (if Input (End_Q) = 16#22#
                  and then Is_Valid_Json_String (Input, Start_I, End_Q - Start_I)
               then
                  I <= End_Q
                  and then Is_Valid_Json_String (Input, I, End_Q - I)));
         pragma Loop_Variant (Increases => I);
      end loop;

      Next_Pos := Limit;
      Status   := Err_Invalid_String;
   end Scan_String;

   function Json_Strings_Equal
     (Input     : Byte_Array;
      Start_A   : Byte_Count;
      Len_A     : Byte_Count;
      Has_Esc_A : Boolean;
      Start_B   : Byte_Count;
      Len_B     : Byte_Count;
      Has_Esc_B : Boolean) return Boolean
   is
      End_A : constant Byte_Count := Start_A + Len_A;
      End_B : constant Byte_Count := Start_B + Len_B;
      IA    : Byte_Count := Start_A;
      IB    : Byte_Count := Start_B;
      CP_A  : Utf8.Code_Point;
      CP_B  : Utf8.Code_Point;
      Nxt_A : Byte_Count;
      Nxt_B : Byte_Count;
      St_A  : Status_Code;
      St_B  : Status_Code;
   begin
      --  Proved fast path: unescaped valid JSON strings are decoded-equal iff byte-equal.
      if not Has_Esc_A and then not Has_Esc_B then
         Lemma_Unescaped_Bytes_Iff_Decode_Equal (Input, Start_A, Len_A, Start_B, Len_B);
         if Len_A /= Len_B then
            return False;
         end if;
         for K in 0 .. Len_A - 1 loop
            if Input (Start_A + K) /= Input (Start_B + K) then
               pragma Assert
                 (not (for all J in 0 .. Len_A - 1 =>
                         Input (Start_A + J) = Input (Start_B + J)));
               return False;
            end if;
            pragma Loop_Invariant
              (for all J in 0 .. K => Input (Start_A + J) = Input (Start_B + J));
         end loop;
         pragma Assert
           (for all J in 0 .. Len_A - 1 => Input (Start_A + J) = Input (Start_B + J));
         return True;
      end if;

      while IA < End_A and then IB < End_B loop
         Step_Json_Char (Input, IA, End_A, CP_A, Nxt_A, St_A);
         Step_Json_Char (Input, IB, End_B, CP_B, Nxt_B, St_B);
         pragma Assert (St_A = Status_Ok and then St_B = Status_Ok);

         if CP_A /= CP_B then
            pragma Assert
              (not Strings_Decode_Equal (Input, IA, End_A - IA, IB, End_B - IB));
            pragma Assert
              (not Strings_Decode_Equal (Input, Start_A, Len_A, Start_B, Len_B));
            return False;
         end if;

         pragma Assert
           (Strings_Decode_Equal (Input, IA, End_A - IA, IB, End_B - IB) =
            Strings_Decode_Equal
              (Input, Nxt_A, End_A - Nxt_A, Nxt_B, End_B - Nxt_B));

         IA := Nxt_A;
         IB := Nxt_B;

         pragma Loop_Invariant (IA >= Start_A and then IA <= End_A);
         pragma Loop_Invariant (IB >= Start_B and then IB <= End_B);
         pragma Loop_Invariant (Is_Valid_Json_String (Input, IA, End_A - IA));
         pragma Loop_Invariant (Is_Valid_Json_String (Input, IB, End_B - IB));
         pragma Loop_Invariant
           (Strings_Decode_Equal (Input, Start_A, Len_A, Start_B, Len_B) =
            Strings_Decode_Equal (Input, IA, End_A - IA, IB, End_B - IB));
         pragma Loop_Variant (Increases => IA);
      end loop;

      pragma Assert
        (Strings_Decode_Equal (Input, IA, End_A - IA, IB, End_B - IB) =
         (IA = End_A and then IB = End_B));
      return IA = End_A and then IB = End_B;
   end Json_Strings_Equal;

   function Hash_Json_String
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Unsigned_32
   with
     Refined_Post =>
       Hash_Json_String'Result =
         Spec_Hash_From (Fnv_Offset_Basis, Input, Start_Pos, Length)
   is
      End_Pos  : constant Byte_Count := Start_Pos + Length;
      I        : Byte_Count  := Start_Pos;
      H        : Unsigned_32 := Fnv_Offset_Basis;
      CP       : Utf8.Code_Point;
      Step_Nxt : Byte_Count;
      Step_St  : Status_Code;
   begin
      while I < End_Pos loop
         Step_Json_Char (Input, I, End_Pos, CP, Step_Nxt, Step_St);
         pragma Assert (Step_St = Status_Ok);
         pragma Assert
           (Spec_Hash_From (H, Input, I, End_Pos - I) =
            Spec_Hash_From (Mix_CP (H, CP), Input, Step_Nxt, End_Pos - Step_Nxt));

         H := Mix_CP (H, CP);
         I := Step_Nxt;

         pragma Loop_Invariant (I >= Start_Pos and then I <= End_Pos);
         pragma Loop_Invariant (Is_Valid_Json_String (Input, I, End_Pos - I));
         pragma Loop_Invariant
           (Spec_Hash_From (Fnv_Offset_Basis, Input, Start_Pos, Length) =
            Spec_Hash_From (H, Input, I, End_Pos - I));
         pragma Loop_Variant (Increases => I);
      end loop;

      return H;
   end Hash_Json_String;

   procedure Lemma_Equal_Strings_Same_Hash
     (Input   : Byte_Array;
      Start_A : Byte_Count;
      Len_A   : Byte_Count;
      Start_B : Byte_Count;
      Len_B   : Byte_Count)
   is
   begin
      Lemma_Spec_Hash_Congruent
        (Fnv_Offset_Basis, Input, Start_A, Len_A, Start_B, Len_B);
   end Lemma_Equal_Strings_Same_Hash;

   procedure Unescape_String
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Out_Buf   : out Byte_Array;
      Out_Len   : out Byte_Count;
      Status    : out Status_Code)
   is
      End_Pos    : constant Byte_Count := Start_Pos + Length;
      I          : Byte_Count := Start_Pos;
      O          : Byte_Count := 0;
      CP         : Utf8.Code_Point;
      Step_Nxt   : Byte_Count;
      Step_St    : Status_Code;
      Enc_Ok     : Boolean;
      Prev_O     : Byte_Count with Ghost;
      Buf_Snap   : Byte_Array (Out_Buf'Range) with Ghost;
   begin
      Out_Buf := [others => 0];

      while I < End_Pos loop
         Step_Json_Char (Input, I, End_Pos, CP, Step_Nxt, Step_St);
         if Step_St /= Status_Ok then
            Out_Len := O;
            Status  := Step_St;
            return;
         end if;

         pragma Assert (Valid_Json_Char_Head (Input, I, Step_Nxt));
         pragma Assert (I + Json_Char_Head_Width (Input, I, Step_Nxt) = Step_Nxt);
         pragma Assert (Json_Char_Head_CP (Input, I, Step_Nxt) = CP);
         Lemma_Append_Valid_Char (Input, Start_Pos, I, Step_Nxt);

         Prev_O   := O;
         Buf_Snap := Out_Buf;
         Utf8.Encode_One (CP, Out_Buf, O, Enc_Ok);
         if not Enc_Ok then
            Out_Len := O;
            Status  := Err_Tape_Full;
            return;
         end if;

         Utf8.Lemma_Utf8_Slice_Frame (Buf_Snap, Out_Buf, 0, Prev_O);
         Utf8.Lemma_Append_Valid_Utf8 (Out_Buf, 0, Prev_O, O);
         Lemma_Utf8_Matches_Frame
           (Input, Start_Pos, I - Start_Pos, Buf_Snap, Out_Buf, 0, Prev_O);
         Lemma_Append_Utf8_Matches
           (Input, Start_Pos, I, Step_Nxt, Out_Buf, 0, Prev_O, O);

         I := Step_Nxt;

         pragma Loop_Invariant (I >= Start_Pos and then I <= End_Pos);
         pragma Loop_Invariant (O <= I - Start_Pos);
         pragma Loop_Invariant (O <= Out_Buf'Length);
         pragma Loop_Invariant (Is_Valid_Json_String (Input, Start_Pos, I - Start_Pos));
         pragma Loop_Invariant (Utf8.Is_Valid_Utf8_Slice (Out_Buf, 0, O));
         pragma Loop_Invariant
           (Utf8_Matches_Json_String (Input, Start_Pos, I - Start_Pos, Out_Buf, 0, O));
         pragma Loop_Invariant
           (if Is_Valid_Json_String (Input, Start_Pos, Length) then
              Is_Valid_Json_String (Input, I, End_Pos - I));
         pragma Loop_Variant (Increases => I);
      end loop;

      Out_Len := O;
      Status  := Status_Ok;
   end Unescape_String;

end Spark_Json.Strings;
