pragma SPARK_Mode (On);

package body Spark_Json.Numbers is

   function Number_Flags_Valid
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Flags     : Unsigned_8) return Boolean
   is
     ((Flags and not (Flag_Is_Negative or Flag_Has_Frac or Flag_Has_Exp)) = 0
      and then ((Flags and Flag_Is_Negative) /= 0) = (Input (Start_Pos) = 16#2D#)
      and then ((Flags and Flag_Has_Frac) /= 0) =
                 (for some K in Start_Pos .. (Start_Pos + Length) - 1 =>
                    Input (K) = 16#2E#)
      and then ((Flags and Flag_Has_Exp) /= 0) =
                 (for some K in Start_Pos .. (Start_Pos + Length) - 1 =>
                    Input (K) = 16#65# or else Input (K) = 16#45#));

   procedure Lemma_Matches_U64_Unique
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      V1, V2    : Unsigned_64)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Length),
     Pre                => Valid_Input (Input)
                           and then Start_Pos <= Input'Length
                           and then Length <= Input'Length - Start_Pos
                           and then Matches_U64 (Input, Start_Pos, Length, V1)
                           and then Matches_U64 (Input, Start_Pos, Length, V2),
     Post               => V1 = V2
   is
   begin
      if Length > 1 then
         Lemma_Matches_U64_Unique (Input, Start_Pos, Length - 1, V1 / 10, V2 / 10);
      end if;
   end Lemma_Matches_U64_Unique;

   procedure Lemma_Matches_U64_Step
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Pref_Len  : Byte_Count;
      Acc       : Unsigned_64;
      D         : Unsigned_64)
   with
     Ghost,
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Pref_Len >= 1
               and then Pref_Len < Input'Length - Start_Pos
               and then Is_Digit_1_9 (Input (Start_Pos))
               and then Matches_U64 (Input, Start_Pos, Pref_Len, Acc)
               and then Is_Digit (Input (Start_Pos + Pref_Len))
               and then D = Unsigned_64 (Input (Start_Pos + Pref_Len) - 16#30#)
               and then Acc <= (Unsigned_64'Last - D) / 10,
     Post   => Matches_U64 (Input, Start_Pos, Pref_Len + 1, Acc * 10 + D)
   is
      New_Val : constant Unsigned_64 := Acc * 10 + D;
   begin
      pragma Assert (New_Val / 10 = Acc);
      pragma Assert (New_Val mod 10 = D);
   end Lemma_Matches_U64_Step;

   procedure Lemma_Matches_U64_Bad_Digit
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Bad_Idx   : Byte_Count;
      V         : Unsigned_64)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Length),
     Pre                => Valid_Input (Input)
                           and then Start_Pos <= Input'Length
                           and then Length <= Input'Length - Start_Pos
                           and then Bad_Idx >= Start_Pos
                           and then Bad_Idx < Start_Pos + Length
                           and then not Is_Digit (Input (Bad_Idx)),
     Post               => not Matches_U64 (Input, Start_Pos, Length, V)
   is
   begin
      if Length > 1 and then Bad_Idx < (Start_Pos + Length) - 1 then
         Lemma_Matches_U64_Bad_Digit (Input, Start_Pos, Length - 1, Bad_Idx, V / 10);
      end if;
   end Lemma_Matches_U64_Bad_Digit;

   procedure Lemma_No_U64_If_Prefix_Overflows
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Pref_Len  : Byte_Count;
      Full_Len  : Byte_Count;
      Acc       : Unsigned_64;
      Limit_V   : Unsigned_64;
      V         : Unsigned_64)
   with
     Ghost,
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Full_Len),
     Pre                => Valid_Input (Input)
                           and then Start_Pos <= Input'Length
                           and then Pref_Len >= 1
                           and then Pref_Len < Full_Len
                           and then Full_Len <= Input'Length - Start_Pos
                           and then Matches_U64 (Input, Start_Pos, Pref_Len, Acc)
                           and then Is_Digit (Input (Start_Pos + Pref_Len))
                           and then Acc >
                             (Limit_V - Unsigned_64 (Input (Start_Pos + Pref_Len) - 16#30#))
                             / 10
                           and then V <= Limit_V,
     Post               => not Matches_U64 (Input, Start_Pos, Full_Len, V)
   is
      D : constant Unsigned_64 := Unsigned_64 (Input (Start_Pos + Pref_Len) - 16#30#);
   begin
      if not Matches_U64 (Input, Start_Pos, Full_Len, V) then
         return;
      end if;

      if Full_Len = Pref_Len + 1 then
         Lemma_Matches_U64_Unique (Input, Start_Pos, Pref_Len, Acc, V / 10);
         pragma Assert (V / 10 = Acc);
         pragma Assert (V mod 10 = D);
         pragma Assert (V <= Limit_V);
         pragma Assert (Acc <= (Limit_V - D) / 10);
      else
         pragma Assert (V / 10 <= Limit_V);
         Lemma_No_U64_If_Prefix_Overflows
           (Input, Start_Pos, Pref_Len, Full_Len - 1, Acc, Limit_V, V / 10);
      end if;
   end Lemma_No_U64_If_Prefix_Overflows;

   function Prove_Bad_Digit_For_V
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Bad_Idx   : Byte_Count;
      V         : Unsigned_64) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos
               and then Bad_Idx >= Start_Pos
               and then Bad_Idx < Start_Pos + Length
               and then not Is_Digit (Input (Bad_Idx)),
     Post   => Prove_Bad_Digit_For_V'Result
               and then not Matches_U64 (Input, Start_Pos, Length, V)
   is
   begin
      Lemma_Matches_U64_Bad_Digit (Input, Start_Pos, Length, Bad_Idx, V);
      return True;
   end Prove_Bad_Digit_For_V;

   function Prove_Overflow_For_V
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Pref_Len  : Byte_Count;
      Full_Len  : Byte_Count;
      Acc       : Unsigned_64;
      Limit_V   : Unsigned_64;
      V         : Unsigned_64) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Pref_Len >= 1
               and then Pref_Len < Full_Len
               and then Full_Len <= Input'Length - Start_Pos
               and then Matches_U64 (Input, Start_Pos, Pref_Len, Acc)
               and then Is_Digit (Input (Start_Pos + Pref_Len))
               and then Acc >
                 (Limit_V - Unsigned_64 (Input (Start_Pos + Pref_Len) - 16#30#))
                 / 10
               and then V <= Limit_V,
     Post   => Prove_Overflow_For_V'Result
               and then not Matches_U64 (Input, Start_Pos, Full_Len, V)
   is
   begin
      Lemma_No_U64_If_Prefix_Overflows
        (Input, Start_Pos, Pref_Len, Full_Len, Acc, Limit_V, V);
      return True;
   end Prove_Overflow_For_V;

   function Prove_Number_End_Eq
     (Input   : Byte_Array;
      Pos     : Byte_Count;
      Int_S   : Byte_Count;
      Int_E   : Byte_Count;
      Frac_E  : Byte_Count;
      Scan_E  : Byte_Count;
      End_P   : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Scan_E
               and then Scan_E <= Input'Length
               and then Int_S in Pos .. Pos + 1
               and then Int_S < Int_E
               and then Int_E <= Frac_E
               and then Frac_E <= Scan_E
               and then (if Int_S = Pos then Input (Pos) /= 16#2D#
                         else Input (Pos) = 16#2D#)
               and then Valid_Int_Part (Input, Int_S, Int_E)
               and then (Int_E = Input'Length or else not Is_Digit (Input (Int_E)))
               and then Valid_Frac_Part (Input, Int_E, Frac_E)
               and then (if Frac_E = Int_E then
                           Int_E = Input'Length or else Input (Int_E) /= 16#2E#
                         else
                           Frac_E = Input'Length or else not Is_Digit (Input (Frac_E)))
               and then Valid_Exp_Part (Input, Frac_E, Scan_E)
               and then (if Scan_E = Frac_E then
                           Frac_E = Input'Length
                           or else (Input (Frac_E) /= 16#65#
                                    and then Input (Frac_E) /= 16#45#)
                         else
                           Scan_E = Input'Length or else not Is_Digit (Input (Scan_E)))
               and then End_P in Pos + 1 .. Input'Length
               and then Is_Valid_Json_Number (Input, Pos, End_P - Pos)
               and then (End_P = Input'Length or else Is_Value_Delimiter (Input (End_P))),
     Post   => Prove_Number_End_Eq'Result
               and then (if Prove_Number_End_Eq'Result then End_P = Scan_E)
   is
   begin
      return True;
   end Prove_Number_End_Eq;

   function Prove_No_Valid_Number_At_Int
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Int_S : Byte_Count;
      End_P : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Int_S in Pos .. Pos + 1
               and then Int_S <= Input'Length
               and then (if Int_S = Pos then Input (Pos) /= 16#2D#
                         else Input (Pos) = 16#2D#)
               and then
                 (Int_S = Input'Length
                  or else (Input (Int_S) = 16#30#
                           and then Int_S + 1 < Input'Length
                           and then Is_Digit (Input (Int_S + 1)))
                  or else not Is_Digit (Input (Int_S)))
               and then End_P in Pos + 1 .. Input'Length
               and then (End_P = Input'Length or else Is_Value_Delimiter (Input (End_P))),
     Post   => Prove_No_Valid_Number_At_Int'Result
               and then not Is_Valid_Json_Number (Input, Pos, End_P - Pos)
   is
   begin
      return True;
   end Prove_No_Valid_Number_At_Int;

   function Prove_No_Valid_Number_At_Frac
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Int_S : Byte_Count;
      Int_E : Byte_Count;
      End_P : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Int_S in Pos .. Pos + 1
               and then Int_S < Int_E
               and then Int_E < Input'Length
               and then (if Int_S = Pos then Input (Pos) /= 16#2D#
                         else Input (Pos) = 16#2D#)
               and then Valid_Int_Part (Input, Int_S, Int_E)
               and then Input (Int_E) = 16#2E#
               and then (Int_E + 1 >= Input'Length or else not Is_Digit (Input (Int_E + 1)))
               and then End_P in Pos + 1 .. Input'Length
               and then (End_P = Input'Length or else Is_Value_Delimiter (Input (End_P))),
     Post   => Prove_No_Valid_Number_At_Frac'Result
               and then not Is_Valid_Json_Number (Input, Pos, End_P - Pos)
   is
   begin
      return True;
   end Prove_No_Valid_Number_At_Frac;

   function Prove_No_Valid_Number_At_Exp
     (Input  : Byte_Array;
      Pos    : Byte_Count;
      Int_S  : Byte_Count;
      Int_E  : Byte_Count;
      Frac_E : Byte_Count;
      Exp_D  : Byte_Count;
      End_P  : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Int_S in Pos .. Pos + 1
               and then Int_S < Int_E
               and then Int_E <= Frac_E
               and then Frac_E < Input'Length
               and then (if Int_S = Pos then Input (Pos) /= 16#2D#
                         else Input (Pos) = 16#2D#)
               and then Valid_Int_Part (Input, Int_S, Int_E)
               and then (Int_E = Input'Length or else not Is_Digit (Input (Int_E)))
               and then Valid_Frac_Part (Input, Int_E, Frac_E)
               and then (if Frac_E = Int_E then Input (Int_E) /= 16#2E#
                         else not Is_Digit (Input (Frac_E)))
               and then (Input (Frac_E) = 16#65# or else Input (Frac_E) = 16#45#)
               and then
                 ((Exp_D = Frac_E + 1
                   and then (Exp_D = Input'Length
                             or else (Input (Exp_D) /= 16#2B#
                                      and then Input (Exp_D) /= 16#2D#)))
                  or else
                  (Exp_D = Frac_E + 2
                   and then Frac_E + 1 < Input'Length
                   and then (Input (Frac_E + 1) = 16#2B#
                             or else Input (Frac_E + 1) = 16#2D#)))
               and then (Exp_D >= Input'Length or else not Is_Digit (Input (Exp_D)))
               and then End_P in Pos + 1 .. Input'Length
               and then (End_P = Input'Length or else Is_Value_Delimiter (Input (End_P))),
     Post   => Prove_No_Valid_Number_At_Exp'Result
               and then not Is_Valid_Json_Number (Input, Pos, End_P - Pos)
   is
   begin
      return True;
   end Prove_No_Valid_Number_At_Exp;

   procedure Scan_Number
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Next_Pos : out Byte_Count;
      Flags    : out Unsigned_8;
      Status   : out Status_Code)
   is
      Limit  : constant Byte_Count := Input'Length;
      I      : Byte_Count := Pos;
      F      : Unsigned_8 := Flag_None;
      Int_S  : Byte_Count with Ghost;
      Int_E  : Byte_Count with Ghost;
      Frac_E : Byte_Count with Ghost;
      Exp_D  : Byte_Count with Ghost;
   begin
      Flags  := Flag_None;
      Status := Err_Invalid_Number;

      --  Optional minus
      if Input (I) = 16#2D# then
         F := F or Flag_Is_Negative;
         I := I + 1;
         if I >= Limit then
            pragma Assert
              (for all End_P in Pos + 1 .. Limit =>
                 (if End_P = Limit or else Is_Value_Delimiter (Input (End_P)) then
                    Prove_No_Valid_Number_At_Int (Input, Pos, I, End_P)));
            Next_Pos := I;
            return;
         end if;
      end if;
      Int_S := I;

      --  Integer part
      if Input (I) = 16#30# then
         I := I + 1;
         if I < Limit and then Is_Digit (Input (I)) then
            pragma Assert
              (for all End_P in Pos + 1 .. Limit =>
                 (if End_P = Limit or else Is_Value_Delimiter (Input (End_P)) then
                    Prove_No_Valid_Number_At_Int (Input, Pos, Int_S, End_P)));
            Next_Pos := I;
            return;
         end if;
      elsif Is_Digit_1_9 (Input (I)) then
         I := I + 1;
         while I < Limit and then Is_Digit (Input (I)) loop
            pragma Loop_Invariant (I > Int_S and then I < Limit);
            pragma Loop_Invariant (All_Digits (Input, Int_S + 1, I));
            pragma Loop_Variant (Increases => I);
            I := I + 1;
         end loop;
      else
         pragma Assert
           (for all End_P in Pos + 1 .. Limit =>
              (if End_P = Limit or else Is_Value_Delimiter (Input (End_P)) then
                 Prove_No_Valid_Number_At_Int (Input, Pos, Int_S, End_P)));
         Next_Pos := I;
         return;
      end if;
      Int_E := I;
      pragma Assert (Valid_Int_Part (Input, Int_S, Int_E));

      --  Optional fraction
      if I < Limit and then Input (I) = 16#2E# then
         F := F or Flag_Has_Frac;
         I := I + 1;
         if I >= Limit or else not Is_Digit (Input (I)) then
            pragma Assert
              (for all End_P in Pos + 1 .. Limit =>
                 (if End_P = Limit or else Is_Value_Delimiter (Input (End_P)) then
                    Prove_No_Valid_Number_At_Frac (Input, Pos, Int_S, Int_E, End_P)));
            Next_Pos := I;
            return;
         end if;
         while I < Limit and then Is_Digit (Input (I)) loop
            pragma Loop_Invariant (I > Int_E and then I < Limit);
            pragma Loop_Invariant (All_Digits (Input, Int_E + 1, I));
            pragma Loop_Variant (Increases => I);
            I := I + 1;
         end loop;
      end if;
      Frac_E := I;
      pragma Assert (Valid_Frac_Part (Input, Int_E, Frac_E));

      --  Optional exponent
      if I < Limit and then (Input (I) = 16#65# or else Input (I) = 16#45#) then
         F := F or Flag_Has_Exp;
         I := I + 1;
         if I < Limit and then (Input (I) = 16#2B# or else Input (I) = 16#2D#) then
            I := I + 1;
         end if;
         Exp_D := I;
         if I >= Limit or else not Is_Digit (Input (I)) then
            pragma Assert
              (for all End_P in Pos + 1 .. Limit =>
                 (if End_P = Limit or else Is_Value_Delimiter (Input (End_P)) then
                    Prove_No_Valid_Number_At_Exp
                      (Input, Pos, Int_S, Int_E, Frac_E, Exp_D, End_P)));
            Next_Pos := I;
            return;
         end if;
         while I < Limit and then Is_Digit (Input (I)) loop
            pragma Loop_Invariant (I >= Exp_D and then I < Limit);
            pragma Loop_Invariant (All_Digits (Input, Exp_D, I));
            pragma Loop_Variant (Increases => I);
            I := I + 1;
         end loop;
      end if;
      pragma Assert (Valid_Exp_Part (Input, Frac_E, I));
      pragma Assert
        (for all End_P in Pos + 1 .. Limit =>
           (if Is_Valid_Json_Number (Input, Pos, End_P - Pos)
               and then (End_P = Limit or else Is_Value_Delimiter (Input (End_P)))
            then
               Prove_Number_End_Eq (Input, Pos, Int_S, Int_E, Frac_E, I, End_P)));

      Next_Pos := I;
      Flags    := F;
      Status   := Status_Ok;
   end Scan_Number;

   procedure Parse_U64_Bounded
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Limit_V   : Unsigned_64;
      Value     : out Unsigned_64;
      Ok        : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos
               and then Limit_V >= 9,
     Post   =>
       (if Ok then
          Value <= Limit_V
          and then Matches_U64 (Input, Start_Pos, Length, Value)
        else
          Value = 0
          and then
            (for all V in 0 .. Limit_V =>
               not Matches_U64 (Input, Start_Pos, Length, V)))
   is
      End_Pos : constant Byte_Count := Start_Pos + Length;
      I       : Byte_Count := Start_Pos;
      Acc     : Unsigned_64;
      D       : Unsigned_64;
   begin
      Value := 0;
      Ok    := False;

      if Length = 0 then
         return;
      end if;

      if Input (I) = 16#30# then
         if I + 1 /= End_Pos then
            return;
         end if;
         Value := 0;
         Ok    := True;
         return;
      elsif not Is_Digit_1_9 (Input (I)) then
         return;
      end if;

      Acc := Unsigned_64 (Input (I) - 16#30#);
      I   := I + 1;
      pragma Assert (Matches_U64 (Input, Start_Pos, 1, Acc));

      while I < End_Pos loop
         pragma Loop_Invariant (I > Start_Pos and then I < End_Pos);
         pragma Loop_Invariant (Acc <= Limit_V);
         pragma Loop_Invariant (Matches_U64 (Input, Start_Pos, I - Start_Pos, Acc));
         pragma Loop_Variant (Increases => I);

         if not Is_Digit (Input (I)) then
            pragma Assert
              (for all V in 0 .. Limit_V =>
                 (if Matches_U64 (Input, Start_Pos, Length, V) then
                    not Prove_Bad_Digit_For_V (Input, Start_Pos, Length, I, V)));
            return;
         end if;

         D := Unsigned_64 (Input (I) - 16#30#);
         if Acc > (Limit_V - D) / 10 then
            pragma Assert
              (for all V in 0 .. Limit_V =>
                 (if Matches_U64 (Input, Start_Pos, Length, V) then
                    not Prove_Overflow_For_V
                          (Input, Start_Pos, I - Start_Pos, Length, Acc, Limit_V, V)));
            return;
         end if;

         Lemma_Matches_U64_Step (Input, Start_Pos, I - Start_Pos, Acc, D);
         Acc := Acc * 10 + D;
         I   := I + 1;
      end loop;

      Value := Acc;
      Ok    := True;
   end Parse_U64_Bounded;

   procedure Parse_I64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Value     : out Integer_64;
      Ok        : out Boolean)
   is
      Max_Neg_Mag : constant Unsigned_64 := 9223372036854775808;
      Max_Pos_Mag : constant Unsigned_64 := 9223372036854775807;
      Mag         : Unsigned_64;
      Sub_Ok      : Boolean;
   begin
      Value := 0;
      Ok    := False;

      if Length = 0 then
         return;
      end if;

      if Input (Start_Pos) = 16#2D# then
         if Length < 2 then
            return;
         end if;
         Parse_U64_Bounded (Input, Start_Pos + 1, Length - 1, Max_Neg_Mag, Mag, Sub_Ok);
         if not Sub_Ok then
            return;
         end if;
         if Mag = Max_Neg_Mag then
            Value := Integer_64'First;
         else
            Value := -Integer_64 (Mag);
         end if;
         Ok := True;
      else
         Parse_U64_Bounded (Input, Start_Pos, Length, Max_Pos_Mag, Mag, Sub_Ok);
         if not Sub_Ok then
            return;
         end if;
         Value := Integer_64 (Mag);
         Ok    := True;
      end if;
   end Parse_I64;

   procedure Parse_U64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Value     : out Unsigned_64;
      Ok        : out Boolean)
   is
   begin
      Parse_U64_Bounded (Input, Start_Pos, Length, Unsigned_64'Last, Value, Ok);
   end Parse_U64;

end Spark_Json.Numbers;
