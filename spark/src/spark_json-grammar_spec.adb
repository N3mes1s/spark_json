pragma SPARK_Mode (On);

package body Spark_Json.Grammar_Spec is

   type Grammar_Mode is
     (Mode_Value,
      Mode_Object_Member,
      Mode_Array_First,
      Mode_Object_First,
      Mode_Array_After,
      Mode_Object_After);

   function Mode_Rank (M : Grammar_Mode) return Natural is
     (case M is
        when Mode_Value         => 0,
        when Mode_Object_Member => 1,
        when Mode_Array_First   => 2,
        when Mode_Object_First  => 2,
        when Mode_Array_After   => 3,
        when Mode_Object_After  => 3);

   Invalid_Res : constant Spec_Result :=
     (Valid => False, End_Pos => 0, Tokens => 0);

   function Skip_Ws
     (Input : Byte_Array;
      Pos   : Byte_Count) return Byte_Count
   is
      P : Byte_Count := Pos;
   begin
      while P < Input'Length and then Is_Whitespace (Input (P)) loop
         pragma Loop_Invariant (P >= Pos and then P < Input'Length);
         pragma Loop_Invariant (All_Whitespace (Input, Pos, P));
         pragma Loop_Variant (Increases => P);
         P := P + 1;
      end loop;
      return P;
   end Skip_Ws;

   procedure Lemma_Skip_Ws_Unique
     (Input : Byte_Array;
      Pos   : Byte_Count;
      P     : Byte_Count)
   is
      W : constant Byte_Count := Skip_Ws (Input, Pos);
   begin
      if P < W then
         pragma Assert (Is_Whitespace (Input (P)));
      elsif W < P then
         pragma Assert (Is_Whitespace (Input (W)));
      end if;
   end Lemma_Skip_Ws_Unique;

   procedure Lemma_Skip_Ws_Advance
     (Input : Byte_Array;
      Pos1  : Byte_Count;
      Pos2  : Byte_Count)
   is
      W2 : constant Byte_Count := Skip_Ws (Input, Pos2);
   begin
      pragma Assert (All_Whitespace (Input, Pos1, W2));
      Lemma_Skip_Ws_Unique (Input, Pos1, W2);
   end Lemma_Skip_Ws_Advance;

   function Spec_Scan_String_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Res   : Spec_String_Result) return Boolean
   is
     (for all End_Q in Pos + 1 .. Input'Length - 1 =>
        (if Input (End_Q) = 16#22#
            and then Strings.Is_Valid_Json_String (Input, Pos + 1, End_Q - (Pos + 1))
         then
            Res.Valid
            and then Res.Inner_Start = Pos + 1
            and then Res.Inner_Len = End_Q - (Pos + 1)
            and then Res.End_Pos = End_Q + 1));

   function Spec_Scan_String
     (Input : Byte_Array;
      Pos   : Byte_Count) return Spec_String_Result
   is
      Inner_Start : Byte_Count;
      Inner_Len   : Byte_Count;
      Next_Pos    : Byte_Count;
      Has_Escape  : Boolean;
      Status      : Status_Code;
   begin
      Strings.Scan_String
        (Input, Pos, Inner_Start, Inner_Len, Next_Pos, Has_Escape, Status);
      pragma Unreferenced (Has_Escape);
      if Status = Status_Ok then
         return
           (Valid       => True,
            Inner_Start => Inner_Start,
            Inner_Len   => Inner_Len,
            End_Pos     => Next_Pos);
      else
         return (Valid => False, Inner_Start => 0, Inner_Len => 0, End_Pos => 0);
      end if;
   end Spec_Scan_String;

   procedure Lemma_Spec_Scan_String_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      End_Q : Byte_Count)
   is
      pragma Unreferenced (Input, Pos, End_Q);
   begin
      null;
   end Lemma_Spec_Scan_String_Complete;

   function Spec_Scan_Number_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      Res   : Spec_Result) return Boolean
   is
     (for all End_P in Pos + 1 .. Input'Length =>
        (if Numbers.Is_Valid_Json_Number (Input, Pos, End_P - Pos)
            and then (End_P = Input'Length
                      or else Is_Value_Delimiter (Input (End_P)))
         then
            Res.Valid
            and then Res.End_Pos = End_P
            and then Res.Tokens = 1));

   function Spec_Scan_Number
     (Input : Byte_Array;
      Pos   : Byte_Count) return Spec_Result
   is
      Next_Pos : Byte_Count;
      Flags    : Unsigned_8;
      Status   : Status_Code;
   begin
      Numbers.Scan_Number (Input, Pos, Next_Pos, Flags, Status);
      pragma Unreferenced (Flags);
      if Status = Status_Ok
        and then (Next_Pos = Input'Length
                  or else Is_Value_Delimiter (Input (Next_Pos)))
      then
         return (Valid => True, End_Pos => Next_Pos, Tokens => 1);
      else
         return Invalid_Res;
      end if;
   end Spec_Scan_Number;

   procedure Lemma_Spec_Scan_Number_Complete
     (Input : Byte_Array;
      Pos   : Byte_Count;
      End_P : Byte_Count)
   is
      pragma Unreferenced (Input, Pos, End_P);
   begin
      null;
   end Lemma_Spec_Scan_Number_Complete;

   --  Pure RFC 8259 syntax recognizer (expression function in body: visible to
   --  local unfolding/equivalence lemmas, completely opaque outside this package).
   function Spec_Syntax_Rec
     (Input     : Byte_Array;
      Mode      : Grammar_Mode;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range) return Spec_Result
   with
     Global             => null,
     Subprogram_Variant =>
       (Decreases => Input'Length - Pos,
        Decreases => Mode_Rank (Mode)),
     Pre                => Valid_Input (Input) and then Pos <= Input'Length,
     Post               =>
       (if Spec_Syntax_Rec'Result.Valid then
          Spec_Syntax_Rec'Result.End_Pos > Pos
          and then Spec_Syntax_Rec'Result.End_Pos <= Input'Length
          and then Spec_Syntax_Rec'Result.Tokens >= 1
          and then Spec_Syntax_Rec'Result.Tokens <=
                     Spec_Syntax_Rec'Result.End_Pos - Pos
          and then (if Mode = Mode_Object_Member then
                      Spec_Syntax_Rec'Result.Tokens >= 3));

   function Spec_Syntax_Rec
     (Input     : Byte_Array;
      Mode      : Grammar_Mode;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range) return Spec_Result
   is
     (declare
        P : constant Byte_Count := Skip_Ws (Input, Pos);
      begin
        (if P = Input'Length then
           Invalid_Res
         else
           (case Mode is
              when Mode_Value =>
                (if Input (P) = 16#6E# then
                   (if Is_Null_Bytes (Input, P) then
                      (Valid => True, End_Pos => P + 4, Tokens => 1)
                    else
                      Invalid_Res)
                 elsif Input (P) = 16#74# then
                   (if Is_True_Bytes (Input, P) then
                      (Valid => True, End_Pos => P + 4, Tokens => 1)
                    else
                      Invalid_Res)
                 elsif Input (P) = 16#66# then
                   (if Is_False_Bytes (Input, P) then
                      (Valid => True, End_Pos => P + 5, Tokens => 1)
                    else
                      Invalid_Res)
                 elsif Input (P) = 16#22# then
                   (declare
                      S : constant Spec_String_Result := Spec_Scan_String (Input, P);
                    begin
                      (if S.Valid then
                         (Valid => True, End_Pos => S.End_Pos, Tokens => 1)
                       else
                         Invalid_Res))
                 elsif Input (P) = 16#2D# or else Is_Digit (Input (P)) then
                   Spec_Scan_Number (Input, P)
                 elsif Input (P) = 16#5B# then
                   (if Rem_Depth = 0 then
                      Invalid_Res
                    else
                      (declare
                         R : constant Spec_Result :=
                           Spec_Syntax_Rec (Input, Mode_Array_First, P + 1, Rem_Depth - 1);
                       begin
                         (if R.Valid then
                            (Valid => True, End_Pos => R.End_Pos, Tokens => 1 + R.Tokens)
                          else
                            Invalid_Res)))
                 elsif Input (P) = 16#7B# then
                   (if Rem_Depth = 0 then
                      Invalid_Res
                    else
                      (declare
                         R : constant Spec_Result :=
                           Spec_Syntax_Rec (Input, Mode_Object_First, P + 1, Rem_Depth - 1);
                       begin
                         (if R.Valid then
                            (Valid => True, End_Pos => R.End_Pos, Tokens => 1 + R.Tokens)
                          else
                            Invalid_Res)))
                 else
                   Invalid_Res),

              when Mode_Array_First =>
                (if Input (P) = 16#5D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 else
                   (declare
                      V : constant Spec_Result :=
                        Spec_Syntax_Rec (Input, Mode_Value, P, Rem_Depth);
                    begin
                      (if not V.Valid then
                         Invalid_Res
                       else
                         (declare
                            R2 : constant Spec_Result :=
                              Spec_Syntax_Rec (Input, Mode_Array_After, V.End_Pos, Rem_Depth);
                          begin
                            (if R2.Valid then
                               (Valid   => True,
                                End_Pos => R2.End_Pos,
                                Tokens  => V.Tokens + R2.Tokens)
                             else
                               Invalid_Res))))),

              when Mode_Array_After =>
                (if Input (P) = 16#5D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 elsif Input (P) = 16#2C# then
                   (declare
                      V : constant Spec_Result :=
                        Spec_Syntax_Rec (Input, Mode_Value, P + 1, Rem_Depth);
                    begin
                      (if not V.Valid then
                         Invalid_Res
                       else
                         (declare
                            R2 : constant Spec_Result :=
                              Spec_Syntax_Rec (Input, Mode_Array_After, V.End_Pos, Rem_Depth);
                          begin
                            (if R2.Valid then
                               (Valid   => True,
                                End_Pos => R2.End_Pos,
                                Tokens  => V.Tokens + R2.Tokens)
                             else
                               Invalid_Res))))
                 else
                   Invalid_Res),

              when Mode_Object_First =>
                (if Input (P) = 16#7D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 else
                   Spec_Syntax_Rec (Input, Mode_Object_Member, P, Rem_Depth)),

              when Mode_Object_Member =>
                (if Input (P) /= 16#22# then
                   Invalid_Res
                 else
                   (declare
                      K : constant Spec_String_Result := Spec_Scan_String (Input, P);
                    begin
                      (if not K.Valid then
                         Invalid_Res
                       else
                         (declare
                            C : constant Byte_Count := Skip_Ws (Input, K.End_Pos);
                          begin
                            (if C = Input'Length or else Input (C) /= 16#3A# then
                               Invalid_Res
                             else
                               (declare
                                  V : constant Spec_Result :=
                                    Spec_Syntax_Rec (Input, Mode_Value, C + 1, Rem_Depth);
                                begin
                                  (if not V.Valid then
                                     Invalid_Res
                                   else
                                     (declare
                                        R2 : constant Spec_Result :=
                                          Spec_Syntax_Rec
                                            (Input, Mode_Object_After, V.End_Pos, Rem_Depth);
                                      begin
                                        (if R2.Valid then
                                           (Valid   => True,
                                            End_Pos => R2.End_Pos,
                                            Tokens  => (1 + V.Tokens) + R2.Tokens)
                                         else
                                           Invalid_Res))))))))),

              when Mode_Object_After =>
                (if Input (P) = 16#7D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 elsif Input (P) = 16#2C# then
                   Spec_Syntax_Rec (Input, Mode_Object_Member, P + 1, Rem_Depth)
                 else
                   Invalid_Res))));

   function Spec_Syntax_Value
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range) return Spec_Result
   is
     (Spec_Syntax_Rec (Input, Mode_Value, Pos, Rem_Depth));

   function Spec_Key_In_Prefix_Rec
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count) return Boolean
   with
     Global             => null,
     Subprogram_Variant => (Decreases => Stop_P - Cur),
     Pre                => Valid_Input (Input)
                           and then Cur <= Stop_P
                           and then Stop_P <= Input'Length
                           and then Key_S <= Input'Length
                           and then Key_L <= Input'Length - Key_S
                           and then Strings.Is_Valid_Json_String (Input, Key_S, Key_L);

   function Spec_Key_In_Prefix_Rec
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count) return Boolean
   is
     (declare
        P : constant Byte_Count := Skip_Ws (Input, Cur);
      begin
        (if P >= Stop_P or else Input (P) /= 16#22# then
           False
         else
           (declare
              K : constant Spec_String_Result := Spec_Scan_String (Input, P);
            begin
              (if not K.Valid then
                 False
               elsif Strings.Strings_Decode_Equal
                       (Input, K.Inner_Start, K.Inner_Len, Key_S, Key_L)
               then
                 True
               else
                 (declare
                    C : constant Byte_Count := Skip_Ws (Input, K.End_Pos);
                  begin
                    (if C >= Stop_P or else Input (C) /= 16#3A# then
                       False
                     else
                       (declare
                          V : constant Spec_Result :=
                            Spec_Syntax_Value (Input, C + 1, Rem_Depth);
                        begin
                          (if not V.Valid or else V.End_Pos >= Stop_P then
                             False
                           else
                             (declare
                                Comma_P : constant Byte_Count :=
                                  Skip_Ws (Input, V.End_Pos);
                              begin
                                (if Comma_P >= Stop_P
                                   or else Input (Comma_P) /= 16#2C#
                                 then
                                   False
                                 else
                                   Spec_Key_In_Prefix_Rec
                                     (Input, Comma_P + 1, Stop_P, Rem_Depth,
                                      Key_S, Key_L)))))))))));

   function Spec_Key_In_Prefix
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count) return Boolean
   is
     (Spec_Key_In_Prefix_Rec (Input, Cur, Stop_P, Rem_Depth, Key_S, Key_L));

   function Spec_Parse_Rec
     (Input     : Byte_Array;
      Mode      : Grammar_Mode;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   with
     Global             => null,
     Subprogram_Variant =>
       (Decreases => Input'Length - Pos,
        Decreases => Mode_Rank (Mode)),
     Pre                => Valid_Input (Input)
                           and then Obj_Start <= Pos
                           and then Pos <= Input'Length,
     Post               =>
       (if Spec_Parse_Rec'Result.Valid then
          Spec_Parse_Rec'Result.End_Pos > Pos
          and then Spec_Parse_Rec'Result.End_Pos <= Input'Length
          and then Spec_Parse_Rec'Result.Tokens >= 1
          and then Spec_Parse_Rec'Result.Tokens <=
                     Spec_Parse_Rec'Result.End_Pos - Pos
          and then (if Mode = Mode_Object_Member then
                      Spec_Parse_Rec'Result.Tokens >= 3));

   function Spec_Parse_Rec
     (Input     : Byte_Array;
      Mode      : Grammar_Mode;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (declare
        P : constant Byte_Count := Skip_Ws (Input, Pos);
      begin
        (if P = Input'Length then
           Invalid_Res
         else
           (case Mode is
              when Mode_Value =>
                (if Input (P) = 16#6E# then
                   (if Is_Null_Bytes (Input, P) then
                      (Valid => True, End_Pos => P + 4, Tokens => 1)
                    else
                      Invalid_Res)
                 elsif Input (P) = 16#74# then
                   (if Is_True_Bytes (Input, P) then
                      (Valid => True, End_Pos => P + 4, Tokens => 1)
                    else
                      Invalid_Res)
                 elsif Input (P) = 16#66# then
                   (if Is_False_Bytes (Input, P) then
                      (Valid => True, End_Pos => P + 5, Tokens => 1)
                    else
                      Invalid_Res)
                 elsif Input (P) = 16#22# then
                   (declare
                      S : constant Spec_String_Result := Spec_Scan_String (Input, P);
                    begin
                      (if S.Valid then
                         (Valid => True, End_Pos => S.End_Pos, Tokens => 1)
                       else
                         Invalid_Res))
                 elsif Input (P) = 16#2D# or else Is_Digit (Input (P)) then
                   Spec_Scan_Number (Input, P)
                 elsif Input (P) = 16#5B# then
                   (if Rem_Depth = 0 then
                      Invalid_Res
                    else
                      (declare
                         R : constant Spec_Result :=
                           Spec_Parse_Rec
                             (Input, Mode_Array_First, P + 1, P + 1,
                              Rem_Depth - 1, Check_Dup);
                       begin
                         (if R.Valid then
                            (Valid => True, End_Pos => R.End_Pos, Tokens => 1 + R.Tokens)
                          else
                            Invalid_Res)))
                 elsif Input (P) = 16#7B# then
                   (if Rem_Depth = 0 then
                      Invalid_Res
                    else
                      (declare
                         R : constant Spec_Result :=
                           Spec_Parse_Rec
                             (Input, Mode_Object_First, P + 1, P + 1,
                              Rem_Depth - 1, Check_Dup);
                       begin
                         (if R.Valid then
                            (Valid => True, End_Pos => R.End_Pos, Tokens => 1 + R.Tokens)
                          else
                            Invalid_Res)))
                 else
                   Invalid_Res),

              when Mode_Array_First =>
                (if Input (P) = 16#5D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 else
                   (declare
                      V : constant Spec_Result :=
                        Spec_Parse_Rec (Input, Mode_Value, P, P, Rem_Depth, Check_Dup);
                    begin
                      (if not V.Valid then
                         Invalid_Res
                       else
                         (declare
                            R2 : constant Spec_Result :=
                              Spec_Parse_Rec
                                (Input, Mode_Array_After, V.End_Pos, V.End_Pos,
                                 Rem_Depth, Check_Dup);
                          begin
                            (if R2.Valid then
                               (Valid   => True,
                                End_Pos => R2.End_Pos,
                                Tokens  => V.Tokens + R2.Tokens)
                             else
                               Invalid_Res))))),

              when Mode_Array_After =>
                (if Input (P) = 16#5D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 elsif Input (P) = 16#2C# then
                   (declare
                      V : constant Spec_Result :=
                        Spec_Parse_Rec
                          (Input, Mode_Value, P + 1, P + 1, Rem_Depth, Check_Dup);
                    begin
                      (if not V.Valid then
                         Invalid_Res
                       else
                         (declare
                            R2 : constant Spec_Result :=
                              Spec_Parse_Rec
                                (Input, Mode_Array_After, V.End_Pos, V.End_Pos,
                                 Rem_Depth, Check_Dup);
                          begin
                            (if R2.Valid then
                               (Valid   => True,
                                End_Pos => R2.End_Pos,
                                Tokens  => V.Tokens + R2.Tokens)
                             else
                               Invalid_Res))))
                 else
                   Invalid_Res),

              when Mode_Object_First =>
                (if Input (P) = 16#7D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 else
                   Spec_Parse_Rec
                     (Input, Mode_Object_Member, Obj_Start, P, Rem_Depth, Check_Dup)),

              when Mode_Object_Member =>
                (if Input (P) /= 16#22# then
                   Invalid_Res
                 else
                   (declare
                      K : constant Spec_String_Result := Spec_Scan_String (Input, P);
                    begin
                      (if not K.Valid then
                         Invalid_Res
                       elsif Check_Dup
                         and then Spec_Key_In_Prefix
                                    (Input, Obj_Start, P, Rem_Depth,
                                     K.Inner_Start, K.Inner_Len)
                       then
                         Invalid_Res
                       else
                         (declare
                            C : constant Byte_Count := Skip_Ws (Input, K.End_Pos);
                          begin
                            (if C = Input'Length or else Input (C) /= 16#3A# then
                               Invalid_Res
                             else
                               (declare
                                  V : constant Spec_Result :=
                                    Spec_Parse_Rec
                                      (Input, Mode_Value, C + 1, C + 1,
                                       Rem_Depth, Check_Dup);
                                begin
                                  (if not V.Valid then
                                     Invalid_Res
                                   else
                                     (declare
                                        R2 : constant Spec_Result :=
                                          Spec_Parse_Rec
                                            (Input, Mode_Object_After, Obj_Start,
                                             V.End_Pos, Rem_Depth, Check_Dup);
                                      begin
                                        (if R2.Valid then
                                           (Valid   => True,
                                            End_Pos => R2.End_Pos,
                                            Tokens  => (1 + V.Tokens) + R2.Tokens)
                                         else
                                           Invalid_Res))))))))),

              when Mode_Object_After =>
                (if Input (P) = 16#7D# then
                   (Valid => True, End_Pos => P + 1, Tokens => 1)
                 elsif Input (P) = 16#2C# then
                   Spec_Parse_Rec
                     (Input, Mode_Object_Member, Obj_Start, P + 1, Rem_Depth, Check_Dup)
                 else
                   Invalid_Res))));

   function Spec_Parse_Value
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (Spec_Parse_Rec (Input, Mode_Value, Pos, Pos, Rem_Depth, Check_Dup));

   function Spec_Array_First
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (Spec_Parse_Rec (Input, Mode_Array_First, Pos, Pos, Rem_Depth, Check_Dup));

   function Spec_Array_After
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (Spec_Parse_Rec (Input, Mode_Array_After, Pos, Pos, Rem_Depth, Check_Dup));

   function Spec_Object_First
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (Spec_Parse_Rec (Input, Mode_Object_First, Obj_Start, Pos, Rem_Depth, Check_Dup));

   function Spec_Object_Member
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (Spec_Parse_Rec (Input, Mode_Object_Member, Obj_Start, Pos, Rem_Depth, Check_Dup));

   function Spec_Object_After
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (Spec_Parse_Rec (Input, Mode_Object_After, Obj_Start, Pos, Rem_Depth, Check_Dup));

   function Spec_Parse_Document
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean) return Spec_Result
   is
     (declare
        V : constant Spec_Result := Spec_Parse_Value (Input, 0, Max_Depth, Check_Dup);
      begin
        (if V.Valid and then Skip_Ws (Input, V.End_Pos) = Input'Length then
           V
         else
           Invalid_Res));

   procedure Lemma_Unfold_Document
     (Input     : Byte_Array;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Max_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Document;

   procedure Lemma_Unfold_Value
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Pos, Rem_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Value;

   procedure Lemma_Unfold_Array_First
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Pos, Rem_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Array_First;

   procedure Lemma_Unfold_Array_After
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Pos, Rem_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Array_After;

   procedure Lemma_Unfold_Object_First
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Obj_Start, Pos, Rem_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Object_First;

   procedure Lemma_Unfold_Object_After
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Obj_Start, Pos, Rem_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Object_After;

   procedure Lemma_Unfold_Object_Member
     (Input     : Byte_Array;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
      pragma Unreferenced (Input, Obj_Start, Pos, Rem_Depth, Check_Dup);
   begin
      null;
   end Lemma_Unfold_Object_Member;

   procedure Lemma_Parse_Rec_Matches_Syntax
     (Input     : Byte_Array;
      Mode      : Grammar_Mode;
      Obj_Start : Byte_Count;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   with
     Global             => null,
     Always_Terminates,
     Subprogram_Variant =>
       (Decreases => Input'Length - Pos,
        Decreases => Mode_Rank (Mode)),
     Pre                => Valid_Input (Input)
                           and then Obj_Start <= Pos
                           and then Pos <= Input'Length
                           and then Spec_Parse_Rec
                                      (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup).Valid,
     Post               => Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
                           Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup)
   is
      P : constant Byte_Count := Skip_Ws (Input, Pos);
   begin
      case Mode is
         when Mode_Value =>
            if Input (P) = 16#5B# then
               Lemma_Parse_Rec_Matches_Syntax
                 (Input, Mode_Array_First, P + 1, P + 1, Rem_Depth - 1, Check_Dup);
               pragma Assert
                 (Spec_Syntax_Rec (Input, Mode_Array_First, P + 1, Rem_Depth - 1) =
                  Spec_Parse_Rec
                    (Input, Mode_Array_First, P + 1, P + 1, Rem_Depth - 1, Check_Dup));
            elsif Input (P) = 16#7B# then
               Lemma_Parse_Rec_Matches_Syntax
                 (Input, Mode_Object_First, P + 1, P + 1, Rem_Depth - 1, Check_Dup);
               pragma Assert
                 (Spec_Syntax_Rec (Input, Mode_Object_First, P + 1, Rem_Depth - 1) =
                  Spec_Parse_Rec
                    (Input, Mode_Object_First, P + 1, P + 1, Rem_Depth - 1, Check_Dup));
            end if;
            pragma Assert
              (Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
               Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup));

         when Mode_Array_First =>
            if Input (P) /= 16#5D# then
               declare
                  V : constant Spec_Result :=
                    Spec_Parse_Rec (Input, Mode_Value, P, P, Rem_Depth, Check_Dup);
               begin
                  Lemma_Parse_Rec_Matches_Syntax
                    (Input, Mode_Value, P, P, Rem_Depth, Check_Dup);
                  Lemma_Parse_Rec_Matches_Syntax
                    (Input, Mode_Array_After, V.End_Pos, V.End_Pos, Rem_Depth, Check_Dup);
                  pragma Assert
                    (Spec_Syntax_Rec (Input, Mode_Value, P, Rem_Depth) = V);
                  pragma Assert
                    (Spec_Syntax_Rec (Input, Mode_Array_After, V.End_Pos, Rem_Depth) =
                     Spec_Parse_Rec
                       (Input, Mode_Array_After, V.End_Pos, V.End_Pos,
                        Rem_Depth, Check_Dup));
               end;
            end if;
            pragma Assert
              (Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
               Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup));

         when Mode_Array_After =>
            if Input (P) = 16#2C# then
               declare
                  V : constant Spec_Result :=
                    Spec_Parse_Rec (Input, Mode_Value, P + 1, P + 1, Rem_Depth, Check_Dup);
               begin
                  Lemma_Parse_Rec_Matches_Syntax
                    (Input, Mode_Value, P + 1, P + 1, Rem_Depth, Check_Dup);
                  Lemma_Parse_Rec_Matches_Syntax
                    (Input, Mode_Array_After, V.End_Pos, V.End_Pos, Rem_Depth, Check_Dup);
                  pragma Assert
                    (Spec_Syntax_Rec (Input, Mode_Value, P + 1, Rem_Depth) = V);
                  pragma Assert
                    (Spec_Syntax_Rec (Input, Mode_Array_After, V.End_Pos, Rem_Depth) =
                     Spec_Parse_Rec
                       (Input, Mode_Array_After, V.End_Pos, V.End_Pos,
                        Rem_Depth, Check_Dup));
               end;
            end if;
            pragma Assert
              (Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
               Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup));

         when Mode_Object_First =>
            if Input (P) /= 16#7D# then
               Lemma_Parse_Rec_Matches_Syntax
                 (Input, Mode_Object_Member, Obj_Start, P, Rem_Depth, Check_Dup);
               pragma Assert
                 (Spec_Syntax_Rec (Input, Mode_Object_Member, P, Rem_Depth) =
                  Spec_Parse_Rec
                    (Input, Mode_Object_Member, Obj_Start, P, Rem_Depth, Check_Dup));
            end if;
            pragma Assert
              (Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
               Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup));

         when Mode_Object_Member =>
            declare
               K : constant Spec_String_Result := Spec_Scan_String (Input, P);
               C : constant Byte_Count         := Skip_Ws (Input, K.End_Pos);
               V : constant Spec_Result        :=
                 Spec_Parse_Rec (Input, Mode_Value, C + 1, C + 1, Rem_Depth, Check_Dup);
            begin
               Lemma_Parse_Rec_Matches_Syntax
                 (Input, Mode_Value, C + 1, C + 1, Rem_Depth, Check_Dup);
               Lemma_Parse_Rec_Matches_Syntax
                 (Input, Mode_Object_After, Obj_Start, V.End_Pos, Rem_Depth, Check_Dup);
               pragma Assert
                 (Spec_Syntax_Rec (Input, Mode_Value, C + 1, Rem_Depth) = V);
               pragma Assert
                 (Spec_Syntax_Rec (Input, Mode_Object_After, V.End_Pos, Rem_Depth) =
                  Spec_Parse_Rec
                    (Input, Mode_Object_After, Obj_Start, V.End_Pos,
                     Rem_Depth, Check_Dup));
            end;
            pragma Assert
              (Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
               Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup));

         when Mode_Object_After =>
            if Input (P) = 16#2C# then
               Lemma_Parse_Rec_Matches_Syntax
                 (Input, Mode_Object_Member, Obj_Start, P + 1, Rem_Depth, Check_Dup);
               pragma Assert
                 (Spec_Syntax_Rec (Input, Mode_Object_Member, P + 1, Rem_Depth) =
                  Spec_Parse_Rec
                    (Input, Mode_Object_Member, Obj_Start, P + 1, Rem_Depth, Check_Dup));
            end if;
            pragma Assert
              (Spec_Syntax_Rec (Input, Mode, Pos, Rem_Depth) =
               Spec_Parse_Rec (Input, Mode, Obj_Start, Pos, Rem_Depth, Check_Dup));
      end case;
   end Lemma_Parse_Rec_Matches_Syntax;

   procedure Lemma_Parse_Value_Matches_Syntax
     (Input     : Byte_Array;
      Pos       : Byte_Count;
      Rem_Depth : Depth_Range;
      Check_Dup : Boolean)
   is
   begin
      Lemma_Parse_Rec_Matches_Syntax
        (Input, Mode_Value, Pos, Pos, Rem_Depth, Check_Dup);
   end Lemma_Parse_Value_Matches_Syntax;

   procedure Lemma_Key_In_Prefix_Empty
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count)
   is
      pragma Unreferenced (Input, Cur, Stop_P, Rem_Depth, Key_S, Key_L);
   begin
      null;
   end Lemma_Key_In_Prefix_Empty;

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
   is
      pragma Unreferenced (Input, Cur, Stop_P, Rem_Depth, Key_S, Key_L,
                           P, K, C, V, Comma_P);
   begin
      null;
   end Lemma_Key_In_Prefix_Step;

   function Spec_Prefix_Reachable_Rec
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range) return Boolean
   with
     Global             => null,
     Subprogram_Variant => (Decreases => Stop_P - Cur),
     Pre                => Valid_Input (Input)
                           and then Cur <= Stop_P
                           and then Stop_P <= Input'Length;

   function Spec_Prefix_Reachable_Rec
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range) return Boolean
   is
     (declare
        P : constant Byte_Count := Skip_Ws (Input, Cur);
      begin
        (if P = Stop_P then
           True
         elsif P > Stop_P or else Input (P) /= 16#22# then
           False
         else
           (declare
              K : constant Spec_String_Result := Spec_Scan_String (Input, P);
            begin
              (if not K.Valid then
                 False
               else
                 (declare
                    C : constant Byte_Count := Skip_Ws (Input, K.End_Pos);
                  begin
                    (if C >= Stop_P or else Input (C) /= 16#3A# then
                       False
                     else
                       (declare
                          V : constant Spec_Result :=
                            Spec_Syntax_Value (Input, C + 1, Rem_Depth);
                        begin
                          (if not V.Valid or else V.End_Pos >= Stop_P then
                             False
                           else
                             (declare
                                Comma_P : constant Byte_Count :=
                                  Skip_Ws (Input, V.End_Pos);
                              begin
                                (if Comma_P >= Stop_P
                                   or else Input (Comma_P) /= 16#2C#
                                 then
                                   False
                                 else
                                   Spec_Prefix_Reachable_Rec
                                     (Input, Comma_P + 1, Stop_P, Rem_Depth)))))))))));

   function Spec_Prefix_Reachable
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range) return Boolean
   is
     (Spec_Prefix_Reachable_Rec (Input, Cur, Stop_P, Rem_Depth));

   procedure Lemma_Prefix_Reachable_Empty
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range)
   is
      pragma Unreferenced (Input, Cur, Stop_P, Rem_Depth);
   begin
      null;
   end Lemma_Prefix_Reachable_Empty;

   procedure Lemma_Key_In_Prefix_Congruent
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      S1, L1    : Byte_Count;
      S2, L2    : Byte_Count)
   is
      P : constant Byte_Count         := Skip_Ws (Input, Cur);
      K : constant Spec_String_Result := Spec_Scan_String (Input, P);
   begin
      if Strings.Strings_Decode_Equal (Input, K.Inner_Start, K.Inner_Len, S1, L1) then
         Strings.Lemma_Strings_Equal_Transitive
           (Input, K.Inner_Start, K.Inner_Len, S1, L1, S2, L2);
      else
         declare
            C       : constant Byte_Count  := Skip_Ws (Input, K.End_Pos);
            V       : constant Spec_Result := Spec_Syntax_Value (Input, C + 1, Rem_Depth);
            Comma_P : constant Byte_Count  := Skip_Ws (Input, V.End_Pos);
         begin
            Lemma_Key_In_Prefix_Congruent
              (Input, Comma_P + 1, Stop_P, Rem_Depth, S1, L1, S2, L2);
         end;
      end if;
   end Lemma_Key_In_Prefix_Congruent;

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
   is
      P : constant Byte_Count := Skip_Ws (Input, Cur);
   begin
      if P = Stop_Old then
         Strings.Lemma_Strings_Equal_Reflexive (Input, K.Inner_Start, K.Inner_Len);
         pragma Assert (Spec_Prefix_Reachable_Rec (Input, Comma_P + 1, Stop_New, Rem_Depth));
      else
         declare
            K0      : constant Spec_String_Result := Spec_Scan_String (Input, P);
            C0      : constant Byte_Count         := Skip_Ws (Input, K0.End_Pos);
            V0      : constant Spec_Result        := Spec_Syntax_Value (Input, C0 + 1, Rem_Depth);
            Comma0  : constant Byte_Count         := Skip_Ws (Input, V0.End_Pos);
         begin
            Lemma_Prefix_Reachable_Append
              (Input, Comma0 + 1, Stop_Old, Stop_New, Rem_Depth, K, C, V, Comma_P);
         end;
      end if;
   end Lemma_Prefix_Reachable_Append;

   procedure Lemma_Key_In_Prefix_Monotone
     (Input     : Byte_Array;
      Cur       : Byte_Count;
      Stop_Old  : Byte_Count;
      Stop_New  : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count)
   is
      P : constant Byte_Count         := Skip_Ws (Input, Cur);
      K : constant Spec_String_Result := Spec_Scan_String (Input, P);
   begin
      if not Strings.Strings_Decode_Equal (Input, K.Inner_Start, K.Inner_Len, Key_S, Key_L) then
         declare
            C       : constant Byte_Count  := Skip_Ws (Input, K.End_Pos);
            V       : constant Spec_Result := Spec_Syntax_Value (Input, C + 1, Rem_Depth);
            Comma_P : constant Byte_Count  := Skip_Ws (Input, V.End_Pos);
         begin
            Lemma_Key_In_Prefix_Monotone
              (Input, Comma_P + 1, Stop_Old, Stop_New, Rem_Depth, Key_S, Key_L);
         end;
      end if;
   end Lemma_Key_In_Prefix_Monotone;

end Spark_Json.Grammar_Spec;
