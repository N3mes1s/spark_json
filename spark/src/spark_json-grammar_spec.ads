pragma SPARK_Mode (On);

with Spark_Json.Numbers;
with Spark_Json.Strings;

--  Standalone pure Ghost formal specification of strict RFC 8259 JSON grammar
--  (recursive-descent reference specification, independent of the iterative
--  parser, tape representation, open stack, and Bloom filter).
--
--  All recursive definitions live in the package body so callers reason via
--  1-step algebraic unfolding lemmas without SMT recursive-axiom blowup.
package Spark_Json.Grammar_Spec
  with Pure, No_Elaboration_Code_All, Ghost
is
   type Spec_Result is record
      Valid   : Boolean    := False;
      End_Pos : Byte_Count := 0;
      Tokens  : Byte_Count := 0;
   end record;

   type Spec_String_Result is record
      Valid       : Boolean    := False;
      Inner_Start : Byte_Count := 0;
      Inner_Len   : Byte_Count := 0;
      End_Pos     : Byte_Count := 0;
   end record;

   function Skip_Ws
     (Input : Byte_Array;
      Pos   : Byte_Count) return Byte_Count
   with
     Global => null,
     Pre    => Valid_Input (Input) and then Pos <= Input'Length,
     Post   => Skip_Ws'Result >= Pos
               and then Skip_Ws'Result <= Input'Length
               and then All_Whitespace (Input, Pos, Skip_Ws'Result)
               and then (Skip_Ws'Result = Input'Length
                         or else not Is_Whitespace (Input (Skip_Ws'Result)));

   procedure Lemma_Skip_Ws_Unique
     (Input : Byte_Array;
      Pos   : Byte_Count;
      P     : Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos <= P
               and then P <= Input'Length
               and then All_Whitespace (Input, Pos, P)
               and then (P = Input'Length or else not Is_Whitespace (Input (P))),
     Post   => P = Skip_Ws (Input, Pos);

   procedure Lemma_Skip_Ws_Advance
     (Input : Byte_Array;
      Pos1  : Byte_Count;
      Pos2  : Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos1 <= Pos2
               and then Pos2 <= Input'Length
               and then All_Whitespace (Input, Pos1, Pos2),
     Post   => Skip_Ws (Input, Pos1) = Skip_Ws (Input, Pos2);

   function Spec_Scan_String_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Res   : Spec_String_Result) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Input (Pos) = 16#22#;

   function Spec_Scan_String
     (Input : Byte_Array;
      Pos   : Byte_Count) return Spec_String_Result
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Input (Pos) = 16#22#,
     Post   =>
       (if Spec_Scan_String'Result.Valid then
          Spec_Scan_String'Result.Inner_Start = Pos + 1
          and then Spec_Scan_String'Result.Inner_Len <= Input'Length - (Pos + 1)
          and then Spec_Scan_String'Result.End_Pos =
                     ((Pos + 1) + Spec_Scan_String'Result.Inner_Len) + 1
          and then Spec_Scan_String'Result.End_Pos <= Input'Length
          and then Input ((Pos + 1) + Spec_Scan_String'Result.Inner_Len) = 16#22#
          and then Strings.Is_Valid_Json_String
                     (Input, Pos + 1, Spec_Scan_String'Result.Inner_Len))
       and then Spec_Scan_String_Complete (Input, Pos, Spec_Scan_String'Result);

   procedure Lemma_Spec_Scan_String_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      End_Q : Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Input (Pos) = 16#22#
               and then End_Q in Pos + 1 .. Input'Length - 1
               and then Input (End_Q) = 16#22#
               and then Strings.Is_Valid_Json_String (Input, Pos + 1, End_Q - (Pos + 1)),
     Post   => Spec_Scan_String (Input, Pos).Valid
               and then Spec_Scan_String (Input, Pos).Inner_Start = Pos + 1
               and then Spec_Scan_String (Input, Pos).Inner_Len = End_Q - (Pos + 1)
               and then Spec_Scan_String (Input, Pos).End_Pos = End_Q + 1;

   function Spec_Scan_Number_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Res   : Spec_Result) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then (Input (Pos) = 16#2D# or else Is_Digit (Input (Pos)));

   function Spec_Scan_Number
     (Input : Byte_Array;
      Pos   : Byte_Count) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then (Input (Pos) = 16#2D# or else Is_Digit (Input (Pos))),
     Post   =>
       (if Spec_Scan_Number'Result.Valid then
          Spec_Scan_Number'Result.End_Pos > Pos
          and then Spec_Scan_Number'Result.End_Pos <= Input'Length
          and then Spec_Scan_Number'Result.Tokens = 1
          and then Numbers.Is_Valid_Json_Number
                     (Input, Pos, Spec_Scan_Number'Result.End_Pos - Pos)
          and then (Spec_Scan_Number'Result.End_Pos = Input'Length
                    or else Is_Value_Delimiter (Input (Spec_Scan_Number'Result.End_Pos))))
       and then Spec_Scan_Number_Complete (Input, Pos, Spec_Scan_Number'Result);

   procedure Lemma_Spec_Scan_Number_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      End_P : Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then (Input (Pos) = 16#2D# or else Is_Digit (Input (Pos)))
               and then End_P in Pos + 1 .. Input'Length
               and then Numbers.Is_Valid_Json_Number (Input, Pos, End_P - Pos)
               and then (End_P = Input'Length
                         or else Is_Value_Delimiter (Input (End_P))),
     Post   => Spec_Scan_Number (Input, Pos).Valid
               and then Spec_Scan_Number (Input, Pos).End_Pos = End_P
               and then Spec_Scan_Number (Input, Pos).Tokens = 1;

   --  Pure RFC 8259 syntax recognizer (without duplicate-key check), used to
   --  skip prior member values inside Spec_Key_In_Prefix without mutual recursion.
   function Spec_Syntax_Value
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input) and then Pos <= Input'Length,
     Post   =>
       (if Spec_Syntax_Value'Result.Valid then
          Spec_Syntax_Value'Result.End_Pos > Pos
          and then Spec_Syntax_Value'Result.End_Pos <= Input'Length
          and then Spec_Syntax_Value'Result.Tokens >= 1
          and then Spec_Syntax_Value'Result.Tokens <=
                     Spec_Syntax_Value'Result.End_Pos - Pos);

   --  True iff decoded string (Key_S, Key_L) equals any direct key in the object
   --  member prefix starting at Cur up to Stop_P.
   function Spec_Key_In_Prefix
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Cur <= Stop_P
               and then Stop_P <= Input'Length
               and then Key_S <= Input'Length
               and then Key_L <= Input'Length - Key_S
               and then Strings.Is_Valid_Json_String (Input, Key_S, Key_L);

   --  Full RFC 8259 recursive-descent grammar productions (with optional unique keys).
   function Spec_Parse_Value
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input) and then Pos <= Input'Length,
     Post   =>
       (if Spec_Parse_Value'Result.Valid then
          Spec_Parse_Value'Result.End_Pos > Pos
          and then Spec_Parse_Value'Result.End_Pos <= Input'Length
          and then Spec_Parse_Value'Result.Tokens >= 1
          and then Spec_Parse_Value'Result.Tokens <=
                     Spec_Parse_Value'Result.End_Pos - Pos);

   function Spec_Array_First
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input) and then Pos <= Input'Length,
     Post   =>
       (if Spec_Array_First'Result.Valid then
          Spec_Array_First'Result.End_Pos > Pos
          and then Spec_Array_First'Result.End_Pos <= Input'Length
          and then Spec_Array_First'Result.Tokens >= 1
          and then Spec_Array_First'Result.Tokens <=
                     Spec_Array_First'Result.End_Pos - Pos);

   function Spec_Array_After
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input) and then Pos <= Input'Length,
     Post   =>
       (if Spec_Array_After'Result.Valid then
          Spec_Array_After'Result.End_Pos > Pos
          and then Spec_Array_After'Result.End_Pos <= Input'Length
          and then Spec_Array_After'Result.Tokens >= 1
          and then Spec_Array_After'Result.Tokens <=
                     Spec_Array_After'Result.End_Pos - Pos);

   function Spec_Object_First
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Obj_Start <= Pos
               and then Pos <= Input'Length,
     Post   =>
       (if Spec_Object_First'Result.Valid then
          Spec_Object_First'Result.End_Pos > Pos
          and then Spec_Object_First'Result.End_Pos <= Input'Length
          and then Spec_Object_First'Result.Tokens >= 1
          and then Spec_Object_First'Result.Tokens <=
                     Spec_Object_First'Result.End_Pos - Pos);

   function Spec_Object_Member
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Obj_Start <= Pos
               and then Pos <= Input'Length,
     Post   =>
       (if Spec_Object_Member'Result.Valid then
          Spec_Object_Member'Result.End_Pos > Pos
          and then Spec_Object_Member'Result.End_Pos <= Input'Length
          and then Spec_Object_Member'Result.Tokens >= 3
          and then Spec_Object_Member'Result.Tokens <=
                     Spec_Object_Member'Result.End_Pos - Pos);

   function Spec_Object_After
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Obj_Start <= Pos
               and then Pos <= Input'Length,
     Post   =>
       (if Spec_Object_After'Result.Valid then
          Spec_Object_After'Result.End_Pos > Pos
          and then Spec_Object_After'Result.End_Pos <= Input'Length
          and then Spec_Object_After'Result.Tokens >= 1
          and then Spec_Object_After'Result.Tokens <=
                     Spec_Object_After'Result.End_Pos - Pos);

   --  Top-level strict RFC 8259 JSON document predicate and exact metrics.
   function Spec_Parse_Document
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global => null,
     Pre    => Valid_Input (Input),
     Post   =>
       (if Spec_Parse_Document'Result.Valid then
          Spec_Parse_Document'Result.End_Pos >= 1
          and then Spec_Parse_Document'Result.End_Pos <= Input'Length
          and then Spec_Parse_Document'Result.Tokens >= 1
          and then Spec_Parse_Document'Result.Tokens <=
                     Spec_Parse_Document'Result.End_Pos);

   function Is_Valid_Json_Document
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean) return Boolean
   is
     (Spec_Parse_Document (Input, Max_Depth, Check_Dup).Valid)
   with
     Global => null,
     Pre    => Valid_Input (Input);

   function Document_Token_Count
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean) return Byte_Count
   is
     (Spec_Parse_Document (Input, Max_Depth, Check_Dup).Tokens)
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Is_Valid_Json_Document (Input, Max_Depth, Check_Dup),
     Post   => Document_Token_Count'Result >= 1
               and then Document_Token_Count'Result <= Input'Length;

   function Document_End_Pos
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean) return Byte_Count
   is
     (Spec_Parse_Document (Input, Max_Depth, Check_Dup).End_Pos)
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Is_Valid_Json_Document (Input, Max_Depth, Check_Dup),
     Post   => Document_End_Pos'Result >= 1
               and then Document_End_Pos'Result <= Input'Length;

   --  1-step algebraic unfolding lemmas (hide recursive bodies from callers).

   procedure Lemma_Unfold_Document
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Is_Valid_Json_Document (Input, Max_Depth, Check_Dup),
     Post   =>
       Spec_Parse_Value (Input, 0, Max_Depth, Check_Dup).Valid
       and then Spec_Parse_Value (Input, 0, Max_Depth, Check_Dup).End_Pos =
                  Document_End_Pos (Input, Max_Depth, Check_Dup)
       and then Spec_Parse_Value (Input, 0, Max_Depth, Check_Dup).Tokens =
                  Document_Token_Count (Input, Max_Depth, Check_Dup)
       and then Skip_Ws (Input, Document_End_Pos (Input, Max_Depth, Check_Dup)) =
                  Input'Length;

   procedure Lemma_Unfold_Value
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos <= Input'Length
               and then Spec_Parse_Value (Input, Pos, Rem_Depth, Check_Dup).Valid,
     Post   =>
       (declare
          P : constant Byte_Count  := Skip_Ws (Input, Pos);
          V : constant Spec_Result := Spec_Parse_Value (Input, Pos, Rem_Depth, Check_Dup);
        begin
          P < Input'Length
          and then Input (P) in 16#22# | 16#2D# | 16#30# .. 16#39#
                              | 16#5B# | 16#66# | 16#6E# | 16#74# | 16#7B#
          and then
            (if Input (P) = 16#6E# then
               Is_Null_Bytes (Input, P) and then V.End_Pos = P + 4 and then V.Tokens = 1
             elsif Input (P) = 16#74# then
               Is_True_Bytes (Input, P) and then V.End_Pos = P + 4 and then V.Tokens = 1
             elsif Input (P) = 16#66# then
               Is_False_Bytes (Input, P) and then V.End_Pos = P + 5 and then V.Tokens = 1
             elsif Input (P) = 16#22# then
               Spec_Scan_String (Input, P).Valid
               and then V.End_Pos = Spec_Scan_String (Input, P).End_Pos
               and then V.Tokens = 1
             elsif Input (P) = 16#2D# or else Is_Digit (Input (P)) then
               Spec_Scan_Number (Input, P).Valid
               and then V.End_Pos = Spec_Scan_Number (Input, P).End_Pos
               and then V.Tokens = 1
             elsif Input (P) = 16#5B# then
               Rem_Depth >= 1
               and then Spec_Array_First (Input, P + 1, Rem_Depth - 1, Check_Dup).Valid
               and then V.End_Pos =
                          Spec_Array_First (Input, P + 1, Rem_Depth - 1, Check_Dup).End_Pos
               and then V.Tokens =
                          1 + Spec_Array_First (Input, P + 1, Rem_Depth - 1, Check_Dup).Tokens
             else
               Rem_Depth >= 1
               and then Spec_Object_First (Input, P + 1, P + 1, Rem_Depth - 1, Check_Dup).Valid
               and then V.End_Pos =
                          Spec_Object_First
                            (Input, P + 1, P + 1, Rem_Depth - 1, Check_Dup).End_Pos
               and then V.Tokens =
                          1 + Spec_Object_First
                                (Input, P + 1, P + 1, Rem_Depth - 1, Check_Dup).Tokens));

   procedure Lemma_Unfold_Array_First
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos <= Input'Length
               and then Spec_Array_First (Input, Pos, Rem_Depth, Check_Dup).Valid,
     Post   =>
       (declare
          P : constant Byte_Count  := Skip_Ws (Input, Pos);
          R : constant Spec_Result := Spec_Array_First (Input, Pos, Rem_Depth, Check_Dup);
        begin
          P < Input'Length
          and then
            (if Input (P) = 16#5D# then
               R.End_Pos = P + 1 and then R.Tokens = 1
             else
               Spec_Parse_Value (Input, P, Rem_Depth, Check_Dup).Valid
               and then Spec_Array_After
                          (Input,
                           Spec_Parse_Value (Input, P, Rem_Depth, Check_Dup).End_Pos,
                           Rem_Depth, Check_Dup).Valid
               and then R.End_Pos =
                          Spec_Array_After
                            (Input,
                             Spec_Parse_Value (Input, P, Rem_Depth, Check_Dup).End_Pos,
                             Rem_Depth, Check_Dup).End_Pos
               and then R.Tokens =
                          Spec_Parse_Value (Input, P, Rem_Depth, Check_Dup).Tokens
                          + Spec_Array_After
                              (Input,
                               Spec_Parse_Value (Input, P, Rem_Depth, Check_Dup).End_Pos,
                               Rem_Depth, Check_Dup).Tokens));

   procedure Lemma_Unfold_Array_After
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos <= Input'Length
               and then Spec_Array_After (Input, Pos, Rem_Depth, Check_Dup).Valid,
     Post   =>
       (declare
          P : constant Byte_Count  := Skip_Ws (Input, Pos);
          R : constant Spec_Result := Spec_Array_After (Input, Pos, Rem_Depth, Check_Dup);
        begin
          P < Input'Length
          and then Input (P) in 16#2C# | 16#5D#
          and then
            (if Input (P) = 16#5D# then
               R.End_Pos = P + 1 and then R.Tokens = 1
             else
               Spec_Parse_Value (Input, P + 1, Rem_Depth, Check_Dup).Valid
               and then Spec_Array_After
                          (Input,
                           Spec_Parse_Value (Input, P + 1, Rem_Depth, Check_Dup).End_Pos,
                           Rem_Depth, Check_Dup).Valid
               and then R.End_Pos =
                          Spec_Array_After
                            (Input,
                             Spec_Parse_Value (Input, P + 1, Rem_Depth, Check_Dup).End_Pos,
                             Rem_Depth, Check_Dup).End_Pos
               and then R.Tokens =
                          Spec_Parse_Value (Input, P + 1, Rem_Depth, Check_Dup).Tokens
                          + Spec_Array_After
                              (Input,
                               Spec_Parse_Value (Input, P + 1, Rem_Depth, Check_Dup).End_Pos,
                               Rem_Depth, Check_Dup).Tokens));

   procedure Lemma_Unfold_Object_First
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Obj_Start <= Pos
               and then Pos <= Input'Length
               and then Spec_Object_First (Input, Obj_Start, Pos, Rem_Depth, Check_Dup).Valid,
     Post   =>
       (declare
          P : constant Byte_Count  := Skip_Ws (Input, Pos);
          R : constant Spec_Result :=
            Spec_Object_First (Input, Obj_Start, Pos, Rem_Depth, Check_Dup);
        begin
          P < Input'Length
          and then
            (if Input (P) = 16#7D# then
               R.End_Pos = P + 1 and then R.Tokens = 1
             else
               Spec_Object_Member (Input, Obj_Start, P, Rem_Depth, Check_Dup) = R));

   procedure Lemma_Unfold_Object_After
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Obj_Start <= Pos
               and then Pos <= Input'Length
               and then Spec_Object_After (Input, Obj_Start, Pos, Rem_Depth, Check_Dup).Valid,
     Post   =>
       (declare
          P : constant Byte_Count  := Skip_Ws (Input, Pos);
          R : constant Spec_Result :=
            Spec_Object_After (Input, Obj_Start, Pos, Rem_Depth, Check_Dup);
        begin
          P < Input'Length
          and then Input (P) in 16#2C# | 16#7D#
          and then
            (if Input (P) = 16#7D# then
               R.End_Pos = P + 1 and then R.Tokens = 1
             else
               Spec_Object_Member (Input, Obj_Start, P + 1, Rem_Depth, Check_Dup) = R));

   procedure Lemma_Unfold_Object_Member
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Obj_Start <= Pos
               and then Pos <= Input'Length
               and then Spec_Object_Member (Input, Obj_Start, Pos, Rem_Depth, Check_Dup).Valid,
     Post   =>
       (declare
          P : constant Byte_Count  := Skip_Ws (Input, Pos);
          M : constant Spec_Result :=
            Spec_Object_Member (Input, Obj_Start, Pos, Rem_Depth, Check_Dup);
        begin
          P < Input'Length
          and then Input (P) = 16#22#
          and then Spec_Scan_String (Input, P).Valid
          and then
            (declare
               K : constant Spec_String_Result := Spec_Scan_String (Input, P);
               C : constant Byte_Count         := Skip_Ws (Input, K.End_Pos);
             begin
               (if Check_Dup then
                  not Spec_Key_In_Prefix
                        (Input, Obj_Start, P, Rem_Depth, K.Inner_Start, K.Inner_Len))
               and then C < Input'Length
               and then Input (C) = 16#3A#
               and then Spec_Parse_Value (Input, C + 1, Rem_Depth, Check_Dup).Valid
               and then
                 (declare
                    V  : constant Spec_Result :=
                      Spec_Parse_Value (Input, C + 1, Rem_Depth, Check_Dup);
                    R2 : constant Spec_Result :=
                      Spec_Object_After (Input, Obj_Start, V.End_Pos, Rem_Depth, Check_Dup);
                  begin
                    R2.Valid
                    and then M.End_Pos = R2.End_Pos
                    and then M.Tokens = (1 + V.Tokens) + R2.Tokens)));

   procedure Lemma_Parse_Value_Matches_Syntax
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos <= Input'Length
               and then Spec_Parse_Value (Input, Pos, Rem_Depth, Check_Dup).Valid,
     Post   => Spec_Syntax_Value (Input, Pos, Rem_Depth) =
               Spec_Parse_Value (Input, Pos, Rem_Depth, Check_Dup);

   procedure Lemma_Key_In_Prefix_Empty
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Cur <= Stop_P
               and then Stop_P <= Input'Length
               and then Skip_Ws (Input, Cur) >= Stop_P
               and then Key_S <= Input'Length
               and then Key_L <= Input'Length - Key_S
               and then Strings.Is_Valid_Json_String (Input, Key_S, Key_L),
     Post   => not Spec_Key_In_Prefix (Input, Cur, Stop_P, Rem_Depth, Key_S, Key_L);

   procedure Lemma_Key_In_Prefix_Step
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count;
      P         : Byte_Count;
      K         : Spec_String_Result;
      C         : Byte_Count;
      V         : Spec_Result;
      Comma_P   : Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Cur <= Stop_P
               and then Stop_P <= Input'Length
               and then P = Skip_Ws (Input, Cur)
               and then P < Stop_P
               and then Input (P) = 16#22#
               and then K = Spec_Scan_String (Input, P)
               and then K.Valid
               and then C = Skip_Ws (Input, K.End_Pos)
               and then C < Stop_P
               and then Input (C) = 16#3A#
               and then V = Spec_Syntax_Value (Input, C + 1, Rem_Depth)
               and then V.Valid
               and then V.End_Pos < Stop_P
               and then Comma_P = Skip_Ws (Input, V.End_Pos)
               and then Comma_P < Stop_P
               and then Input (Comma_P) = 16#2C#
               and then Key_S <= Input'Length
               and then Key_L <= Input'Length - Key_S
               and then Strings.Is_Valid_Json_String (Input, Key_S, Key_L),
     Post   => Spec_Key_In_Prefix (Input, Cur, Stop_P, Rem_Depth, Key_S, Key_L) =
                 (Strings.Strings_Decode_Equal
                    (Input, K.Inner_Start, K.Inner_Len, Key_S, Key_L)
                  or else Spec_Key_In_Prefix
                            (Input, Comma_P + 1, Stop_P, Rem_Depth, Key_S, Key_L));

   --  True iff walking well-formed RFC 8259 object members starting at Cur
   --  reaches Stop_P cleanly (Skip_Ws (Cur_End) = Stop_P).
   function Spec_Prefix_Reachable
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Cur <= Stop_P
               and then Stop_P <= Input'Length;

   procedure Lemma_Prefix_Reachable_Empty
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Cur <= Stop_P
               and then Stop_P <= Input'Length
               and then Skip_Ws (Input, Cur) = Stop_P,
     Post   => Spec_Prefix_Reachable (Input, Cur, Stop_P, Rem_Depth);

   procedure Lemma_Key_In_Prefix_Congruent
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      S1, L1    : Byte_Count;
      S2, L2    : Byte_Count)
   with
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Stop_P - Cur),
     Pre                => Valid_Input (Input)
                           and then Cur <= Stop_P
                           and then Stop_P <= Input'Length
                           and then S1 <= Input'Length
                           and then L1 <= Input'Length - S1
                           and then S2 <= Input'Length
                           and then L2 <= Input'Length - S2
                           and then Strings.Is_Valid_Json_String (Input, S1, L1)
                           and then Strings.Is_Valid_Json_String (Input, S2, L2)
                           and then Strings.Strings_Decode_Equal (Input, S1, L1, S2, L2)
                           and then Spec_Key_In_Prefix (Input, Cur, Stop_P, Rem_Depth, S1, L1),
     Post               => Spec_Key_In_Prefix (Input, Cur, Stop_P, Rem_Depth, S2, L2);

   procedure Lemma_Prefix_Reachable_Append
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_Old  : Byte_Count;
      Stop_New  : Byte_Count;
      Rem_Depth : Depth_Range;
      K         : Spec_String_Result;
      C         : Byte_Count;
      V         : Spec_Result;
      Comma_P   : Byte_Count)
   with
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Stop_Old - Cur),
     Pre                => Valid_Input (Input)
                           and then Cur <= Stop_Old
                           and then Stop_Old < Stop_New
                           and then Stop_New <= Input'Length
                           and then Spec_Prefix_Reachable (Input, Cur, Stop_Old, Rem_Depth)
                           and then Input (Stop_Old) = 16#22#
                           and then K = Spec_Scan_String (Input, Stop_Old)
                           and then K.Valid
                           and then C = Skip_Ws (Input, K.End_Pos)
                           and then C < Stop_New
                           and then Input (C) = 16#3A#
                           and then V = Spec_Syntax_Value (Input, C + 1, Rem_Depth)
                           and then V.Valid
                           and then V.End_Pos < Stop_New
                           and then Comma_P = Skip_Ws (Input, V.End_Pos)
                           and then Comma_P < Stop_New
                           and then Input (Comma_P) = 16#2C#
                           and then Skip_Ws (Input, Comma_P + 1) = Stop_New,
     Post               => Spec_Prefix_Reachable (Input, Cur, Stop_New, Rem_Depth)
                           and then Spec_Key_In_Prefix
                                      (Input, Cur, Stop_New, Rem_Depth,
                                       K.Inner_Start, K.Inner_Len);

   procedure Lemma_Key_In_Prefix_Monotone
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_Old  : Byte_Count;
      Stop_New  : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count)
   with
     Global             => null,
     Always_Terminates,
     Subprogram_Variant => (Decreases => Stop_Old - Cur),
     Pre                => Valid_Input (Input)
                           and then Cur <= Stop_Old
                           and then Stop_Old <= Stop_New
                           and then Stop_New <= Input'Length
                           and then Key_S <= Input'Length
                           and then Key_L <= Input'Length - Key_S
                           and then Strings.Is_Valid_Json_String (Input, Key_S, Key_L)
                           and then Spec_Key_In_Prefix (Input, Cur, Stop_Old, Rem_Depth, Key_S, Key_L),
     Post               => Spec_Key_In_Prefix (Input, Cur, Stop_New, Rem_Depth, Key_S, Key_L);

end Spark_Json.Grammar_Spec;
