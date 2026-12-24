pragma SPARK_Mode (On);

package body Spark_Json.Utf8 is

   procedure Lemma_Extend_Utf8_Head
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
               and then Valid_Utf8_Head (Input, Pos, Limit1),
     Post   => Valid_Utf8_Head (Input, Pos, Limit2)
               and then Utf8_Head_Width (Input, Pos, Limit2) =
                        Utf8_Head_Width (Input, Pos, Limit1)
   is
   begin
      null;
   end Lemma_Extend_Utf8_Head;

   procedure Lemma_Append_Valid_Utf8
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Mid       : Byte_Count;
      Next      : Byte_Count)
   is
      W : Positive;
   begin
      if Start_Pos = Mid then
         pragma Assert (Is_Valid_Utf8_Slice (Input, Next, 0));
      else
         W := Utf8_Head_Width (Input, Start_Pos, Mid);
         Lemma_Extend_Utf8_Head (Input, Start_Pos, Mid, Next);
         Lemma_Append_Valid_Utf8 (Input, Start_Pos + W, Mid, Next);
      end if;
   end Lemma_Append_Valid_Utf8;

   procedure Lemma_Utf8_Slice_Frame
     (Buf_Old   : Byte_Array;
      Buf_New   : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count)
   is
      W : Positive;
   begin
      if Length > 0 then
         W := Utf8_Head_Width (Buf_Old, Start_Pos, Start_Pos + Length);
         pragma Assert (Valid_Utf8_Head (Buf_New, Start_Pos, Start_Pos + Length));
         pragma Assert (Utf8_Head_Width (Buf_New, Start_Pos, Start_Pos + Length) = W);
         Lemma_Utf8_Slice_Frame (Buf_Old, Buf_New, Start_Pos + W, Length - W);
      end if;
   end Lemma_Utf8_Slice_Frame;

   procedure Lemma_Utf8_Decode_Injective
     (Input : Byte_Array;
      P1    : Byte_Count;
      L1    : Byte_Count;
      P2    : Byte_Count;
      L2    : Byte_Count)
   is
      W1 : constant Positive := Utf8_Head_Width (Input, P1, L1);
      W2 : constant Positive := Utf8_Head_Width (Input, P2, L2);
   begin
      pragma Assert (W1 = Encoded_Length (Decode_Head_CP (Input, P1, L1)));
      pragma Assert (W2 = Encoded_Length (Decode_Head_CP (Input, P2, L2)));
      pragma Assert (W1 = W2);
   end Lemma_Utf8_Decode_Injective;

   procedure Decode_One
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Limit    : Byte_Count;
      CP       : out Code_Point;
      Next_Pos : out Byte_Count;
      Valid    : out Boolean)
   is
      B0         : constant Byte := Input (Pos);
      B1, B2, B3 : Byte;
      Rem_Len    : constant Byte_Count := Limit - Pos;
      Val        : Unsigned_32;
   begin
      CP       := 0;
      Next_Pos := Pos;
      Valid    := False;

      if B0 <= 16#7F# then
         CP       := Unsigned_32 (B0);
         Next_Pos := Pos + 1;
         Valid    := True;
         return;
      end if;

      if B0 in 16#C2# .. 16#DF# then
         if Rem_Len >= 2 then
            B1 := Input (Pos + 1);
            if Is_Cont_Byte (B1) then
               Val := Shift_Left (Unsigned_32 (B0 and 16#1F#), 6)
                      or Unsigned_32 (B1 and 16#3F#);
               CP       := Val;
               Next_Pos := Pos + 2;
               Valid    := True;
            end if;
         end if;
         return;
      end if;

      if B0 in 16#E0# .. 16#EF# then
         if Rem_Len >= 3 then
            B1 := Input (Pos + 1);
            B2 := Input (Pos + 2);
            if Is_Cont_Byte (B2)
              and then
                ((B0 = 16#E0# and then B1 in 16#A0# .. 16#BF#)
                 or else (B0 in 16#E1# .. 16#EC# and then Is_Cont_Byte (B1))
                 or else (B0 = 16#ED# and then B1 in 16#80# .. 16#9F#)
                 or else (B0 in 16#EE# .. 16#EF# and then Is_Cont_Byte (B1)))
            then
               Val := Shift_Left (Unsigned_32 (B0 and 16#0F#), 12)
                      or Shift_Left (Unsigned_32 (B1 and 16#3F#), 6)
                      or Unsigned_32 (B2 and 16#3F#);
               CP       := Val;
               Next_Pos := Pos + 3;
               Valid    := True;
            end if;
         end if;
         return;
      end if;

      if B0 in 16#F0# .. 16#F4# then
         if Rem_Len >= 4 then
            B1 := Input (Pos + 1);
            B2 := Input (Pos + 2);
            B3 := Input (Pos + 3);
            if Is_Cont_Byte (B2)
              and then Is_Cont_Byte (B3)
              and then
                ((B0 = 16#F0# and then B1 in 16#90# .. 16#BF#)
                 or else (B0 in 16#F1# .. 16#F3# and then Is_Cont_Byte (B1))
                 or else (B0 = 16#F4# and then B1 in 16#80# .. 16#8F#))
            then
               Val := Shift_Left (Unsigned_32 (B0 and 16#07#), 18)
                      or Shift_Left (Unsigned_32 (B1 and 16#3F#), 12)
                      or Shift_Left (Unsigned_32 (B2 and 16#3F#), 6)
                      or Unsigned_32 (B3 and 16#3F#);
               CP       := Val;
               Next_Pos := Pos + 4;
               Valid    := True;
            end if;
         end if;
         return;
      end if;
   end Decode_One;

   procedure Encode_One
     (CP      : Code_Point;
      Out_Buf : in out Byte_Array;
      Out_Pos : in out Byte_Count;
      Ok      : out Boolean)
   is
      Need : constant Positive := Encoded_Length (CP);
   begin
      if Out_Buf'Length - Out_Pos < Need then
         Ok := False;
         return;
      end if;

      if CP <= 16#7F# then
         Out_Buf (Out_Pos) := Byte (CP);
         Out_Pos := Out_Pos + 1;
      elsif CP <= 16#7FF# then
         Out_Buf (Out_Pos)     := Byte (16#C0# or Shift_Right (CP, 6));
         Out_Buf (Out_Pos + 1) := Byte (16#80# or (CP and 16#3F#));
         Out_Pos := Out_Pos + 2;
      elsif CP <= 16#FFFF# then
         Out_Buf (Out_Pos)     := Byte (16#E0# or Shift_Right (CP, 12));
         Out_Buf (Out_Pos + 1) := Byte (16#80# or (Shift_Right (CP, 6) and 16#3F#));
         Out_Buf (Out_Pos + 2) := Byte (16#80# or (CP and 16#3F#));
         Out_Pos := Out_Pos + 3;
      else
         Out_Buf (Out_Pos)     := Byte (16#F0# or Shift_Right (CP, 18));
         Out_Buf (Out_Pos + 1) := Byte (16#80# or (Shift_Right (CP, 12) and 16#3F#));
         Out_Buf (Out_Pos + 2) := Byte (16#80# or (Shift_Right (CP, 6) and 16#3F#));
         Out_Buf (Out_Pos + 3) := Byte (16#80# or (CP and 16#3F#));
         Out_Pos := Out_Pos + 4;
      end if;

      Ok := True;
   end Encode_One;

end Spark_Json.Utf8;
