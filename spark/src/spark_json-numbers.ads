pragma SPARK_Mode (On);

package Spark_Json.Numbers
  with Pure, No_Elaboration_Code_All
is
   --  Pure Ghost specification of strict RFC 8259 Section 6 number grammar:
   --    number = [ minus ] int [ frac ] [ exp ]
   --    int    = '0' / ( digit1-9 *DIGIT )
   --    frac   = '.' 1*DIGIT
   --    exp    = ('e' / 'E') [ '-' / '+' ] 1*DIGIT
   function Is_Valid_Json_Number
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos;

   --  Pure Ghost specification: Input(Start_Pos .. Start_Pos + Length - 1)
   --  is a strict RFC 8259 unsigned integer whose exact base-10 value is Val.
   function Matches_U64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Val       : Unsigned_64) return Boolean
   with
     Ghost,
     Global             => null,
     Subprogram_Variant => (Decreases => Length),
     Pre                => Valid_Input (Input)
                           and then Start_Pos <= Input'Length
                           and then Length <= Input'Length - Start_Pos;

   --  Pure Ghost specification: Input(Start_Pos .. Start_Pos + Length - 1)
   --  is a strict RFC 8259 signed integer whose exact base-10 value is Val.
   function Matches_I64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Val       : Integer_64) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos;

   --  Pure Ghost specification: Flags carries the exact RFC 8259 metadata bits
   --  for Input(Start_Pos .. Start_Pos + Length - 1) (sign, fraction, exponent,
   --  with no stray bits). Completed in the package body so existentials and
   --  bitmask operations do not leak into callers' universal quantifiers.
   function Number_Flags_Valid
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Flags     : Unsigned_8) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length >= 1
               and then Length <= Input'Length - Start_Pos;

   procedure Scan_Number
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Next_Pos : out Byte_Count;
      Flags    : out Unsigned_8;
      Status   : out Status_Code)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then (Input (Pos) = 16#2D# or else Is_Digit (Input (Pos))),
     Post   =>
       (if Status = Status_Ok then
          Next_Pos > Pos
          and then Next_Pos <= Input'Length
          and then Is_Valid_Json_Number (Input, Pos, Next_Pos - Pos)
          and then Number_Flags_Valid (Input, Pos, Next_Pos - Pos, Flags)
          and then (Flags and not (Flag_Is_Negative or Flag_Has_Frac or Flag_Has_Exp)) = 0
          and then ((Flags and Flag_Is_Negative) /= 0) = (Input (Pos) = 16#2D#)
          and then ((Flags and Flag_Has_Frac) /= 0) =
                     (for some K in Pos .. Next_Pos - 1 => Input (K) = 16#2E#)
          and then ((Flags and Flag_Has_Exp) /= 0) =
                     (for some K in Pos .. Next_Pos - 1 =>
                        Input (K) = 16#65# or else Input (K) = 16#45#)
          and then (if Next_Pos < Input'Length then
                      not Is_Digit (Input (Next_Pos))
                      and then
                        (if (Flags and Flag_Has_Frac) = 0
                           and then (Flags and Flag_Has_Exp) = 0
                         then Input (Next_Pos) /= 16#2E#)
                      and then
                        (if (Flags and Flag_Has_Exp) = 0 then
                           Input (Next_Pos) /= 16#65#
                           and then Input (Next_Pos) /= 16#45#))
        else
          Status = Err_Invalid_Number
          and then Next_Pos >= Pos
          and then Next_Pos <= Input'Length)
       and then
         (for all End_P in Pos + 1 .. Input'Length =>
            (if Is_Valid_Json_Number (Input, Pos, End_P - Pos)
                and then (End_P = Input'Length
                          or else Is_Value_Delimiter (Input (End_P)))
             then
                Status = Status_Ok and then Next_Pos = End_P));

   --  Verified exact 64-bit signed integer decoder: proved BOTH sound AND complete.
   procedure Parse_I64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Value     : out Integer_64;
      Ok        : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos,
     Post   =>
       (if Ok then
          Matches_I64 (Input, Start_Pos, Length, Value)
        else
          Value = 0
          and then (for all V in Integer_64 =>
                      not Matches_I64 (Input, Start_Pos, Length, V)));

   --  Verified exact 64-bit unsigned integer decoder: proved BOTH sound AND complete.
   procedure Parse_U64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Value     : out Unsigned_64;
      Ok        : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Start_Pos <= Input'Length
               and then Length <= Input'Length - Start_Pos,
     Post   =>
       (if Ok then
          Matches_U64 (Input, Start_Pos, Length, Value)
        else
          Value = 0
          and then (for all V in Unsigned_64 =>
                      not Matches_U64 (Input, Start_Pos, Length, V)));

private

   function All_Digits
     (Input   : Byte_Array;
      From    : Byte_Count;
      To_Excl : Byte_Count) return Boolean
   is
     (for all K in From .. To_Excl - 1 => Is_Digit (Input (K)))
   with
     Ghost,
     Pre => Valid_Input (Input)
            and then From <= To_Excl
            and then To_Excl <= Input'Length;

   function Valid_Int_Part
     (Input : Byte_Array;
      S, E  : Byte_Count) return Boolean
   is
     (S < E
      and then
        ((Input (S) = 16#30# and then E = S + 1)
         or else
         (Is_Digit_1_9 (Input (S)) and then All_Digits (Input, S + 1, E))))
   with
     Ghost,
     Pre => Valid_Input (Input) and then S <= E and then E <= Input'Length;

   function Valid_Frac_Part
     (Input : Byte_Array;
      S, E  : Byte_Count) return Boolean
   is
     (E = S
      or else
        (E >= S + 2
         and then Input (S) = 16#2E#
         and then All_Digits (Input, S + 1, E)))
   with
     Ghost,
     Pre => Valid_Input (Input) and then S <= E and then E <= Input'Length;

   function Valid_Exp_Part
     (Input : Byte_Array;
      S, E  : Byte_Count) return Boolean
   is
     (E = S
      or else
        (E >= S + 2
         and then (Input (S) = 16#65# or else Input (S) = 16#45#)
         and then
           (All_Digits (Input, S + 1, E)
            or else
              (E >= S + 3
               and then (Input (S + 1) = 16#2B# or else Input (S + 1) = 16#2D#)
               and then All_Digits (Input, S + 2, E)))))
   with
     Ghost,
     Pre => Valid_Input (Input) and then S <= E and then E <= Input'Length;

   function Is_Valid_Json_Number
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count) return Boolean
   is
     (Length >= 1
      and then
        (for some Int_S in Start_Pos .. Start_Pos + 1 =>
           Int_S < Start_Pos + Length
           and then (if Int_S = Start_Pos then Input (Start_Pos) /= 16#2D#
                     else Input (Start_Pos) = 16#2D#)
           and then
             (for some Int_E in Int_S + 1 .. Start_Pos + Length =>
                Valid_Int_Part (Input, Int_S, Int_E)
                and then
                  (for some Frac_E in Int_E .. Start_Pos + Length =>
                     Valid_Frac_Part (Input, Int_E, Frac_E)
                     and then Valid_Exp_Part (Input, Frac_E, Start_Pos + Length)))));

   function I64_Magnitude (V : Integer_64) return Unsigned_64 is
     (if V = Integer_64'First then 9223372036854775808
      elsif V < 0 then Unsigned_64 (-V)
      else Unsigned_64 (V))
   with Ghost;

   function Matches_U64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Val       : Unsigned_64) return Boolean
   is
     (if Length = 0 then
        False
      elsif Length = 1 then
        Is_Digit (Input (Start_Pos))
        and then Val = Unsigned_64 (Input (Start_Pos) - 16#30#)
      else
        Is_Digit_1_9 (Input (Start_Pos))
        and then Is_Digit (Input ((Start_Pos + Length) - 1))
        and then Val mod 10 = Unsigned_64 (Input ((Start_Pos + Length) - 1) - 16#30#)
        and then Matches_U64 (Input, Start_Pos, Length - 1, Val / 10));

   function Matches_I64
     (Input     : Byte_Array;
      Start_Pos : Byte_Count;
      Length    : Byte_Count;
      Val       : Integer_64) return Boolean
   is
     (if Length = 0 then
        False
      elsif Input (Start_Pos) = 16#2D# then
        Val <= 0
        and then Length >= 2
        and then Matches_U64 (Input, Start_Pos + 1, Length - 1, I64_Magnitude (Val))
      else
        Val >= 0
        and then Matches_U64 (Input, Start_Pos, Length, Unsigned_64 (Val)));

end Spark_Json.Numbers;
