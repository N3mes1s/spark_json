pragma SPARK_Mode (On);

package body Spark_Json.Completeness_Model is

   function Chain_In_Spec_Prefix
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Chain_Hd  : Link_Index;
      Obj_Start : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range) return Boolean
   is
     (if Chain_Hd = No_Link then
        True
      else
        Spec_Key_In_Prefix
          (Input, Obj_Start, Stop_P, Rem_Depth,
           Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length)
        and then
          Chain_In_Spec_Prefix
            (Input, Tape, Tape_Len, Tape (Chain_Hd).Link,
             Obj_Start, Stop_P, Rem_Depth));

   function Object_Pending_Valid
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Last_Key  : Link_Index;
      Frame     : Spec_Frame;
      Rem_Depth : Depth_Range) return Boolean
   is
     (Obj_Start <= Frame.Prefix_Stop
      and then Frame.Prefix_Stop < Input'Length
      and then Spec_Prefix_Reachable (Input, Obj_Start, Frame.Prefix_Stop, Rem_Depth)
      and then Last_Key < Tape_Len
      and then Tape (Last_Key).Kind = Tok_Key
      and then Chain_In_Spec_Prefix
                 (Input, Tape, Tape_Len, Tape (Last_Key).Link,
                  Obj_Start, Frame.Prefix_Stop, Rem_Depth)
      and then Input (Frame.Prefix_Stop) = 16#22#
      and then Spec_Scan_String (Input, Frame.Prefix_Stop).Valid
      and then Spec_Scan_String (Input, Frame.Prefix_Stop).Inner_Start =
                 Tape (Last_Key).Start_Pos
      and then Spec_Scan_String (Input, Frame.Prefix_Stop).Inner_Len =
                 Tape (Last_Key).Length
      and then Spec_Scan_String (Input, Frame.Prefix_Stop).End_Pos = Frame.Pending_Key_End
      and then Frame.Pending_Key_End <= Input'Length
      and then Frame.Pending_Colon < Input'Length
      and then Frame.Pending_Colon = Skip_Ws (Input, Frame.Pending_Key_End)
      and then Input (Frame.Pending_Colon) = 16#3A#
      and then Spec_Syntax_Value (Input, Frame.Pending_Colon + 1, Rem_Depth).Valid
      and then Spec_Syntax_Value (Input, Frame.Pending_Colon + 1, Rem_Depth).End_Pos =
                 Frame.Child_End);

   function Ancestor_Frame_Valid
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      D          : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count) return Boolean
   is
     (D >= 1
      and then D <= Max_Depth
      and then Open_Stack (D).Start_Byte < Input'Length
      and then Spec_Stack (D).Child_End <= Input'Length
      and then Spec_Stack (D).Frame_End <= Input'Length
      and then
        (if D = 1 then
           Spec_Stack (D).Frame_End = Doc_End
           and then Spec_Stack (D).After_Sum = 0
         else
           Spec_Stack (D - 1).After_Sum <= Doc_Toks
           and then Spec_Stack (D - 1).Tail_Toks <= Doc_Toks - Spec_Stack (D - 1).After_Sum
           and then Spec_Stack (D).Frame_End = Spec_Stack (D - 1).Child_End
           and then Spec_Stack (D).After_Sum =
                      Spec_Stack (D - 1).Tail_Toks + Spec_Stack (D - 1).After_Sum)
      and then Spec_Stack (D).After_Sum <= Doc_Toks
      and then Spec_Stack (D).Tail_Toks <= Doc_Toks - Spec_Stack (D).After_Sum
      and then
        (if Open_Stack (D).Kind = Container_Array then
           Spec_Array_After
             (Input, Spec_Stack (D).Child_End, Max_Depth - D, Check_Dup).Valid
           and then Spec_Array_After
                      (Input, Spec_Stack (D).Child_End, Max_Depth - D, Check_Dup).End_Pos =
                      Spec_Stack (D).Frame_End
           and then Spec_Array_After
                      (Input, Spec_Stack (D).Child_End, Max_Depth - D, Check_Dup).Tokens =
                      Spec_Stack (D).Tail_Toks
         else
           Open_Stack (D).Start_Byte + 1 <= Spec_Stack (D).Child_End
           and then Spec_Object_After
                      (Input, Open_Stack (D).Start_Byte + 1,
                       Spec_Stack (D).Child_End, Max_Depth - D, Check_Dup).Valid
           and then Spec_Object_After
                      (Input, Open_Stack (D).Start_Byte + 1,
                       Spec_Stack (D).Child_End, Max_Depth - D, Check_Dup).End_Pos =
                      Spec_Stack (D).Frame_End
           and then Spec_Object_After
                      (Input, Open_Stack (D).Start_Byte + 1,
                       Spec_Stack (D).Child_End, Max_Depth - D, Check_Dup).Tokens =
                      Spec_Stack (D).Tail_Toks
           and then
             (if Check_Dup then
                Object_Pending_Valid
                  (Input, Tape, Tape_Len,
                   Open_Stack (D).Start_Byte + 1,
                   Key_Stack (D).Last_Key_Idx,
                   Spec_Stack (D),
                   Max_Depth - D))))
   with
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length
            and then Valid_Key_Links (Input, Tape, Tape_Len)
            and then D >= 1
            and then D <= Max_Depth
            and then Doc_End <= Input'Length
            and then Doc_Toks <= Input'Length;

   function Ancestors_Chain_Valid
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Top_D      : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count) return Boolean
   is
     (if Top_D = 0 then
        True
      else
        Ancestor_Frame_Valid
          (Input, Tape, Tape_Len, Open_Stack, Key_Stack, Spec_Stack,
           Top_D, Max_Depth, Check_Dup, Doc_End, Doc_Toks)
        and then
          Ancestors_Chain_Valid
            (Input, Tape, Tape_Len, Open_Stack, Key_Stack, Spec_Stack,
             Top_D - 1, Max_Depth, Check_Dup, Doc_End, Doc_Toks))
   with
     Relaxed_Initialization => Tape,
     Subprogram_Variant     => (Decreases => Top_D),
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length
            and then Valid_Key_Links (Input, Tape, Tape_Len)
            and then Top_D <= Max_Depth
            and then Doc_End <= Input'Length
            and then Doc_Toks <= Input'Length;

   function Ancestors_Valid
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Depth      : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count) return Boolean
   is
     (Valid_Key_Links (Input, Tape, Tape_Len)
      and then
        (if Depth >= 1 then
           Ancestors_Chain_Valid
             (Input, Tape, Tape_Len, Open_Stack, Key_Stack, Spec_Stack,
              Depth - 1, Max_Depth, Check_Dup, Doc_End, Doc_Toks)
           and then
             (if Depth = 1 then
                Spec_Stack (1).Frame_End = Doc_End
                and then Spec_Stack (1).After_Sum = 0
              else
                Spec_Stack (Depth - 1).After_Sum <= Doc_Toks
                and then Spec_Stack (Depth - 1).Tail_Toks <=
                           Doc_Toks - Spec_Stack (Depth - 1).After_Sum
                and then Spec_Stack (Depth).Frame_End = Spec_Stack (Depth - 1).Child_End
                and then Spec_Stack (Depth).After_Sum =
                           Spec_Stack (Depth - 1).Tail_Toks + Spec_Stack (Depth - 1).After_Sum)
           and then Spec_Stack (Depth).After_Sum <= Doc_Toks));

   procedure Lemma_Chain_Empty
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range)
   is
      pragma Unreferenced (Input, Tape, Tape_Len, Obj_Start, Stop_P, Rem_Depth);
   begin
      null;
   end Lemma_Chain_Empty;

   procedure Lemma_Chain_Frame
     (Input     : Byte_Array;
      Tape_Old  : Tape_Array;
      Tape_New  : Tape_Array;
      Old_Len   : Tape_Count;
      New_Len   : Tape_Count;
      Chain_Hd  : Link_Index;
      Obj_Start : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range)
   is
   begin
      if Chain_Hd /= No_Link then
         Lemma_Chain_Frame
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Tape_Old (Chain_Hd).Link, Obj_Start, Stop_P, Rem_Depth);
      end if;
   end Lemma_Chain_Frame;

   procedure Lemma_Chain_Monotone
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Chain_Hd  : Link_Index;
      Obj_Start : Byte_Count;
      Stop_Old  : Byte_Count;
      Stop_New  : Byte_Count;
      Rem_Depth : Depth_Range)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     =>
       (Decreases => (if Chain_Hd = No_Link then 0 else Chain_Hd + 1)),
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Obj_Start <= Stop_Old
                               and then Stop_Old <= Stop_New
                               and then Stop_New <= Input'Length
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key))
                               and then Chain_In_Spec_Prefix
                                          (Input, Tape, Tape_Len, Chain_Hd,
                                           Obj_Start, Stop_Old, Rem_Depth),
     Post                   => Chain_In_Spec_Prefix
                                 (Input, Tape, Tape_Len, Chain_Hd,
                                  Obj_Start, Stop_New, Rem_Depth)
   is
   begin
      if Chain_Hd /= No_Link then
         Lemma_Key_In_Prefix_Monotone
           (Input, Obj_Start, Stop_Old, Stop_New, Rem_Depth,
            Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length);
         Lemma_Chain_Monotone
           (Input, Tape, Tape_Len, Tape (Chain_Hd).Link,
            Obj_Start, Stop_Old, Stop_New, Rem_Depth);
      end if;
   end Lemma_Chain_Monotone;

   procedure Lemma_Not_In_Spec_Prefix_Implies_Key_Not_In_Chain
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Chain_Hd  : Link_Index;
      Obj_Start : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range;
      Key_S     : Byte_Count;
      Key_L     : Byte_Count)
   is
   begin
      if Chain_Hd = No_Link then
         Lemma_Key_Not_In_Empty_Chain (Input, Tape, Tape_Len, Key_S, Key_L);
      else
         Lemma_Key_Chain_Step (Input, Tape, Tape_Len, Chain_Hd, Key_S, Key_L);
         if Strings.Strings_Decode_Equal
              (Input, Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length, Key_S, Key_L)
         then
            Lemma_Key_In_Prefix_Congruent
              (Input, Obj_Start, Stop_P, Rem_Depth,
               Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length,
               Key_S, Key_L);
         end if;
         Lemma_Not_In_Spec_Prefix_Implies_Key_Not_In_Chain
           (Input, Tape, Tape_Len, Tape (Chain_Hd).Link,
            Obj_Start, Stop_P, Rem_Depth, Key_S, Key_L);
      end if;
   end Lemma_Not_In_Spec_Prefix_Implies_Key_Not_In_Chain;

   procedure Lemma_Make_Object_Pending_Valid
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Last_Key  : Tape_Index;
      Frame     : Spec_Frame;
      Rem_Depth : Depth_Range)
   is
      pragma Unreferenced (Input, Tape, Tape_Len, Obj_Start, Last_Key, Frame, Rem_Depth);
   begin
      null;
   end Lemma_Make_Object_Pending_Valid;

   procedure Lemma_Object_Pending_Frame
     (Input     : Byte_Array;
      Tape_Old  : Tape_Array;
      Tape_New  : Tape_Array;
      Old_Len   : Tape_Count;
      New_Len   : Tape_Count;
      Obj_Start : Byte_Count;
      Last_Key  : Link_Index;
      Frame     : Spec_Frame;
      Rem_Depth : Depth_Range)
   is
   begin
      Lemma_Chain_Frame
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Tape_Old (Last_Key).Link, Obj_Start, Frame.Prefix_Stop, Rem_Depth);
   end Lemma_Object_Pending_Frame;

   procedure Lemma_Object_Advance_After_Comma
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Last_Key  : Link_Index;
      Frame     : Spec_Frame;
      Comma_P   : Byte_Index;
      Stop_New  : Byte_Count;
      Rem_Depth : Depth_Range)
   is
      K : constant Spec_String_Result := Spec_Scan_String (Input, Frame.Prefix_Stop);
      C : constant Byte_Count         := Frame.Pending_Colon;
      V : constant Spec_Result        :=
        Spec_Syntax_Value (Input, Frame.Pending_Colon + 1, Rem_Depth);
   begin
      Lemma_Prefix_Reachable_Append
        (Input, Obj_Start, Frame.Prefix_Stop, Stop_New, Rem_Depth, K, C, V, Comma_P);
      Lemma_Chain_Monotone
        (Input, Tape, Tape_Len, Tape (Last_Key).Link,
         Obj_Start, Frame.Prefix_Stop, Stop_New, Rem_Depth);
   end Lemma_Object_Advance_After_Comma;

   procedure Lemma_Ancestors_Init
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
      pragma Unreferenced (Input, Tape, Open_Stack, Key_Stack, Spec_Stack,
                           Max_Depth, Check_Dup, Doc_End, Doc_Toks);
   begin
      null;
   end Lemma_Ancestors_Init;

   procedure Preserve_Ancestors_Chain
     (Input     : Byte_Array;
      Tape_Old  : Tape_Array;
      Tape_New  : Tape_Array;
      Old_Len   : Tape_Count;
      New_Len   : Tape_Count;
      Open_Old  : Open_Stack_Array;
      Open_New  : Open_Stack_Array;
      Key_Old   : Key_Stack_Array;
      Key_New   : Key_Stack_Array;
      Spec_Old  : Spec_Stack_Array;
      Spec_New  : Spec_Stack_Array;
      Top_D     : Depth_Range;
      Max_Depth : Depth_Range;
      Check_Dup : Boolean;
      Doc_End   : Byte_Count;
      Doc_Toks  : Byte_Count)
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Top_D),
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Top_D <= Max_Depth
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all D in 1 .. Top_D =>
                                    Open_New (D) = Open_Old (D)
                                    and then Key_New (D) = Key_Old (D)
                                    and then Spec_New (D) = Spec_Old (D))
                               and then Ancestors_Chain_Valid
                                          (Input, Tape_Old, Old_Len,
                                           Open_Old, Key_Old, Spec_Old,
                                           Top_D, Max_Depth, Check_Dup, Doc_End, Doc_Toks),
     Post                   => Ancestors_Chain_Valid
                                 (Input, Tape_New, New_Len,
                                  Open_New, Key_New, Spec_New,
                                  Top_D, Max_Depth, Check_Dup, Doc_End, Doc_Toks)
   is
   begin
      if Top_D >= 1 then
         if Open_Old (Top_D).Kind = Container_Object and then Check_Dup then
            Lemma_Object_Pending_Frame
              (Input, Tape_Old, Tape_New, Old_Len, New_Len,
               Open_Old (Top_D).Start_Byte + 1,
               Key_Old (Top_D).Last_Key_Idx,
               Spec_Old (Top_D),
               Max_Depth - Top_D);
         end if;
         Preserve_Ancestors_Chain
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Open_Old, Open_New, Key_Old, Key_New, Spec_Old, Spec_New,
            Top_D - 1, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
      end if;
   end Preserve_Ancestors_Chain;

   procedure Lemma_Ancestors_Preserve
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Open_Stack : Open_Stack_Array;
      Key_Old    : Key_Stack_Array;
      Key_New    : Key_Stack_Array;
      Spec_Old   : Spec_Stack_Array;
      Spec_New   : Spec_Stack_Array;
      Depth      : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
   begin
      if Depth >= 2 then
         Preserve_Ancestors_Chain
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Open_Stack, Open_Stack, Key_Old, Key_New, Spec_Old, Spec_New,
            Depth - 1, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
      end if;
   end Lemma_Ancestors_Preserve;

   procedure Lemma_Ancestors_Push
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Open_Old   : Open_Stack_Array;
      Open_New   : Open_Stack_Array;
      Key_Old    : Key_Stack_Array;
      Key_New    : Key_Stack_Array;
      Spec_Old   : Spec_Stack_Array;
      Spec_New   : Spec_Stack_Array;
      Old_Depth  : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count;
      Child_End  : Byte_Count)
   is
      pragma Unreferenced (Child_End);
   begin
      if Old_Depth >= 2 then
         Preserve_Ancestors_Chain
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Open_Old, Open_New, Key_Old, Key_New, Spec_Old, Spec_New,
            Old_Depth - 1, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
      end if;
      if Old_Depth >= 1 then
         if Open_Old (Old_Depth).Kind = Container_Object and then Check_Dup then
            Lemma_Object_Pending_Frame
              (Input, Tape_Old, Tape_New, Old_Len, New_Len,
               Open_Old (Old_Depth).Start_Byte + 1,
               Key_Old (Old_Depth).Last_Key_Idx,
               Spec_Old (Old_Depth),
               Max_Depth - Old_Depth);
         end if;
         pragma Assert
           (Ancestor_Frame_Valid
              (Input, Tape_New, New_Len, Open_New, Key_New, Spec_New,
               Old_Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks));
      end if;
   end Lemma_Ancestors_Push;

   procedure Lemma_Ancestors_Pop
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Old_Depth  : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
   begin
      if Old_Depth >= 2 then
         Preserve_Ancestors_Chain
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Open_Stack, Open_Stack, Key_Stack, Key_Stack, Spec_Stack, Spec_Stack,
            Old_Depth - 1, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
      end if;
   end Lemma_Ancestors_Pop;

   function Complete_Valid
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Depth      : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count) return Boolean
   is
     (if not Doc_Valid then
        True
      else
        Valid_Key_Links (Input, Tape, Tape_Len)
        and then Ancestors_Valid
                   (Input, Tape, Tape_Len, Open_Stack, Key_Stack, Spec_Stack,
                    Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks)
        and then Skip_Ws (Input, Doc_End) = Input'Length
        and then
          (if Depth >= 1 then
             Open_Stack (Depth).Start_Byte < Pos
             and then Spec_Stack (Depth).Frame_End <= Input'Length
             and then Spec_Stack (Depth).After_Sum <= Doc_Toks)
        and then
          (case Mode is
             when Mode_Value =>
               (if Depth = 0 then
                  Pos = 0
                  and then Tape_Len = 0
                  and then Spec_Parse_Value
                             (Input, 0, Max_Depth, Check_Dup).Valid
                  and then Spec_Parse_Value
                             (Input, 0, Max_Depth, Check_Dup).End_Pos = Doc_End
                  and then Spec_Parse_Value
                             (Input, 0, Max_Depth, Check_Dup).Tokens = Doc_Toks
                else
                  Spec_Stack (Depth).Child_End <= Input'Length
                  and then Spec_Parse_Value
                             (Input, Pos, Max_Depth - Depth, Check_Dup).Valid
                  and then Spec_Parse_Value
                             (Input, Pos, Max_Depth - Depth, Check_Dup).End_Pos =
                             Spec_Stack (Depth).Child_End
                  and then Spec_Stack (Depth).Tail_Toks <=
                             Doc_Toks - Spec_Stack (Depth).After_Sum
                  and then Spec_Parse_Value
                             (Input, Pos, Max_Depth - Depth, Check_Dup).Tokens <=
                             (Doc_Toks - Spec_Stack (Depth).After_Sum)
                             - Spec_Stack (Depth).Tail_Toks
                  and then Tape_Len =
                             ((Doc_Toks - Spec_Stack (Depth).After_Sum)
                              - Spec_Stack (Depth).Tail_Toks)
                             - Spec_Parse_Value
                                 (Input, Pos, Max_Depth - Depth, Check_Dup).Tokens
                  and then
                    (if Open_Stack (Depth).Kind = Container_Array then
                       Spec_Array_After
                         (Input, Spec_Stack (Depth).Child_End,
                          Max_Depth - Depth, Check_Dup).Valid
                       and then Spec_Array_After
                                  (Input, Spec_Stack (Depth).Child_End,
                                   Max_Depth - Depth, Check_Dup).End_Pos =
                                  Spec_Stack (Depth).Frame_End
                       and then Spec_Array_After
                                  (Input, Spec_Stack (Depth).Child_End,
                                   Max_Depth - Depth, Check_Dup).Tokens =
                                  Spec_Stack (Depth).Tail_Toks
                     else
                       Open_Stack (Depth).Start_Byte + 1 <= Spec_Stack (Depth).Child_End
                       and then Spec_Object_After
                                  (Input, Open_Stack (Depth).Start_Byte + 1,
                                   Spec_Stack (Depth).Child_End,
                                   Max_Depth - Depth, Check_Dup).Valid
                       and then Spec_Object_After
                                  (Input, Open_Stack (Depth).Start_Byte + 1,
                                   Spec_Stack (Depth).Child_End,
                                   Max_Depth - Depth, Check_Dup).End_Pos =
                                  Spec_Stack (Depth).Frame_End
                       and then Spec_Object_After
                                  (Input, Open_Stack (Depth).Start_Byte + 1,
                                   Spec_Stack (Depth).Child_End,
                                   Max_Depth - Depth, Check_Dup).Tokens =
                                  Spec_Stack (Depth).Tail_Toks
                       and then
                         (if Check_Dup then
                            Object_Pending_Valid
                              (Input, Tape, Tape_Len,
                               Open_Stack (Depth).Start_Byte + 1,
                               Key_Stack (Depth).Last_Key_Idx,
                               Spec_Stack (Depth),
                               Max_Depth - Depth)))),
             when Mode_Array_First =>
               Depth >= 1
               and then Spec_Array_First
                          (Input, Pos, Max_Depth - Depth, Check_Dup).Valid
               and then Spec_Array_First
                          (Input, Pos, Max_Depth - Depth, Check_Dup).End_Pos =
                          Spec_Stack (Depth).Frame_End
               and then Spec_Array_First
                          (Input, Pos, Max_Depth - Depth, Check_Dup).Tokens <=
                          Doc_Toks - Spec_Stack (Depth).After_Sum
               and then Tape_Len =
                          (Doc_Toks - Spec_Stack (Depth).After_Sum)
                          - Spec_Array_First
                              (Input, Pos, Max_Depth - Depth, Check_Dup).Tokens,
             when Mode_Object_First =>
               Depth >= 1
               and then Spec_Object_First
                          (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                           Max_Depth - Depth, Check_Dup).Valid
               and then Spec_Object_First
                          (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                           Max_Depth - Depth, Check_Dup).End_Pos =
                          Spec_Stack (Depth).Frame_End
               and then Spec_Object_First
                          (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                           Max_Depth - Depth, Check_Dup).Tokens <=
                          Doc_Toks - Spec_Stack (Depth).After_Sum
               and then Tape_Len =
                          (Doc_Toks - Spec_Stack (Depth).After_Sum)
                          - Spec_Object_First
                              (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                               Max_Depth - Depth, Check_Dup).Tokens
               and then
                 (if Check_Dup then
                    Pos = Open_Stack (Depth).Start_Byte + 1
                    and then Key_Stack (Depth).Last_Key_Idx = No_Link),
             when Mode_Object_Key =>
               Depth >= 1
               and then Spec_Object_Member
                          (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                           Max_Depth - Depth, Check_Dup).Valid
               and then Spec_Object_Member
                          (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                           Max_Depth - Depth, Check_Dup).End_Pos =
                          Spec_Stack (Depth).Frame_End
               and then Spec_Object_Member
                          (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                           Max_Depth - Depth, Check_Dup).Tokens <=
                          Doc_Toks - Spec_Stack (Depth).After_Sum
               and then Tape_Len =
                          (Doc_Toks - Spec_Stack (Depth).After_Sum)
                          - Spec_Object_Member
                              (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                               Max_Depth - Depth, Check_Dup).Tokens
               and then
                 (if Check_Dup then
                    Open_Stack (Depth).Start_Byte + 1 <= Spec_Stack (Depth).Prefix_Stop
                    and then Spec_Stack (Depth).Prefix_Stop <= Input'Length
                    and then Spec_Stack (Depth).Prefix_Stop = Skip_Ws (Input, Pos)
                    and then Spec_Prefix_Reachable
                               (Input, Open_Stack (Depth).Start_Byte + 1,
                                Spec_Stack (Depth).Prefix_Stop,
                                Max_Depth - Depth)
                    and then
                      (Key_Stack (Depth).Last_Key_Idx = No_Link
                       or else
                         (Key_Stack (Depth).Last_Key_Idx < Tape_Len
                          and then Tape (Key_Stack (Depth).Last_Key_Idx).Kind = Tok_Key))
                    and then Chain_In_Spec_Prefix
                               (Input, Tape, Tape_Len,
                                Key_Stack (Depth).Last_Key_Idx,
                                Open_Stack (Depth).Start_Byte + 1,
                                Spec_Stack (Depth).Prefix_Stop,
                                Max_Depth - Depth)),
             when Mode_After_Value =>
               (if Depth = 0 then
                  Pos = Doc_End
                  and then Tape_Len = Doc_Toks
                else
                  Pos = Spec_Stack (Depth).Child_End
                  and then Spec_Stack (Depth).Tail_Toks <=
                             Doc_Toks - Spec_Stack (Depth).After_Sum
                  and then Tape_Len =
                             (Doc_Toks - Spec_Stack (Depth).After_Sum)
                             - Spec_Stack (Depth).Tail_Toks
                  and then
                    (if Open_Stack (Depth).Kind = Container_Array then
                       Spec_Array_After
                         (Input, Pos, Max_Depth - Depth, Check_Dup).Valid
                       and then Spec_Array_After
                                  (Input, Pos, Max_Depth - Depth, Check_Dup).End_Pos =
                                  Spec_Stack (Depth).Frame_End
                       and then Spec_Array_After
                                  (Input, Pos, Max_Depth - Depth, Check_Dup).Tokens =
                                  Spec_Stack (Depth).Tail_Toks
                     else
                       Spec_Object_After
                         (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                          Max_Depth - Depth, Check_Dup).Valid
                       and then Spec_Object_After
                                  (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                                   Max_Depth - Depth, Check_Dup).End_Pos =
                                  Spec_Stack (Depth).Frame_End
                       and then Spec_Object_After
                                  (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
                                   Max_Depth - Depth, Check_Dup).Tokens =
                                  Spec_Stack (Depth).Tail_Toks
                       and then
                         (if Check_Dup then
                            Object_Pending_Valid
                              (Input, Tape, Tape_Len,
                               Open_Stack (Depth).Start_Byte + 1,
                               Key_Stack (Depth).Last_Key_Idx,
                               Spec_Stack (Depth),
                               Max_Depth - Depth))))));

   procedure Lemma_Complete_Init
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
   begin
      if Doc_Valid then
         Lemma_Unfold_Document (Input, Max_Depth, Check_Dup);
         Lemma_Ancestors_Init
           (Input, Tape, Open_Stack, Key_Stack, Spec_Stack,
            Max_Depth, Check_Dup, Doc_End, Doc_Toks);
      end if;
   end Lemma_Complete_Init;

   procedure Lemma_Complete_Finalize
     (Input        : Byte_Array;
      Tape         : Tape_Array;
      Tape_Len     : Tape_Count;
      End_Of_Value : Byte_Count;
      Pos          : Byte_Count;
      Open_Stack   : Open_Stack_Array;
      Key_Stack    : Key_Stack_Array;
      Spec_Stack   : Spec_Stack_Array;
      Max_Depth    : Depth_Range;
      Check_Dup    : Boolean;
      Doc_Valid    : Boolean;
      Doc_End      : Byte_Count;
      Doc_Toks     : Byte_Count)
   is
      pragma Unreferenced (Tape, Tape_Len, Open_Stack, Key_Stack, Spec_Stack,
                           Max_Depth, Check_Dup, Doc_End, Doc_Toks);
   begin
      if Doc_Valid then
         Lemma_Skip_Ws_Unique (Input, End_Of_Value, Pos);
      end if;
   end Lemma_Complete_Finalize;

   procedure Lemma_Complete_After_Skip
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Old_P      : Byte_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Depth      : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
      pragma Unreferenced (Tape, Tape_Len, Key_Stack, Spec_Stack, Doc_End, Doc_Toks);
   begin
      if Doc_Valid then
         Lemma_Skip_Ws_Unique (Input, Old_P, Pos);
         if Open_Stack (Depth).Kind = Container_Array then
            Lemma_Unfold_Array_After (Input, Old_P, Max_Depth - Depth, Check_Dup);
         else
            Lemma_Unfold_Object_After
              (Input, Open_Stack (Depth).Start_Byte + 1, Old_P,
               Max_Depth - Depth, Check_Dup);
         end if;
      end if;
   end Lemma_Complete_After_Skip;

   procedure Lemma_Complete_After_Comma
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Old_P      : Byte_Count;
      Comma_P    : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : in out Spec_Stack_Array;
      Depth      : Depth_Range;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
   begin
      if not Doc_Valid then
         return;
      end if;

      Lemma_Skip_Ws_Unique (Input, Old_P, Comma_P);
      if Open_Stack (Depth).Kind = Container_Array then
         Lemma_Unfold_Array_After (Input, Old_P, Max_Depth - Depth, Check_Dup);
         declare
            Rem_D    : constant Depth_Range      := Max_Depth - Depth;
            V        : constant Spec_Result      :=
              Spec_Parse_Value (Input, Comma_P + 1, Rem_D, Check_Dup);
            A        : constant Spec_Result      :=
              Spec_Array_After (Input, V.End_Pos, Rem_D, Check_Dup);
            Spec_Old : constant Spec_Stack_Array := Spec_Stack;
         begin
            Spec_Stack (Depth).Child_End := V.End_Pos;
            Spec_Stack (Depth).Tail_Toks := A.Tokens;
            Lemma_Ancestors_Preserve
              (Input, Tape, Tape, Tape_Len, Tape_Len,
               Open_Stack, Key_Stack, Key_Stack, Spec_Old, Spec_Stack,
               Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
         end;
      else
         Lemma_Unfold_Object_After
           (Input, Open_Stack (Depth).Start_Byte + 1, Old_P,
            Max_Depth - Depth, Check_Dup);
         if Check_Dup then
            declare
               Obj_S    : constant Byte_Count       := Open_Stack (Depth).Start_Byte + 1;
               Rem_D    : constant Depth_Range      := Max_Depth - Depth;
               Stop_New : constant Byte_Count       := Skip_Ws (Input, Comma_P + 1);
               Spec_Old : constant Spec_Stack_Array := Spec_Stack;
            begin
               Lemma_Object_Advance_After_Comma
                 (Input, Tape, Tape_Len, Obj_S,
                  Key_Stack (Depth).Last_Key_Idx, Spec_Stack (Depth),
                  Comma_P, Stop_New, Rem_D);
               Spec_Stack (Depth).Prefix_Stop := Stop_New;
               Lemma_Ancestors_Preserve
                 (Input, Tape, Tape, Tape_Len, Tape_Len,
                  Open_Stack, Key_Stack, Key_Stack, Spec_Old, Spec_Stack,
                  Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
            end;
         end if;
      end if;
   end Lemma_Complete_After_Comma;

   procedure Lemma_Complete_Close_Container
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Old_P      : Byte_Count;
      Close_Byte : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Old_Depth  : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
   begin
      if not Doc_Valid then
         return;
      end if;

      Lemma_Skip_Ws_Unique (Input, Old_P, Close_Byte);
      case Mode is
         when Mode_Array_First =>
            Lemma_Unfold_Array_First (Input, Old_P, Max_Depth - Old_Depth, Check_Dup);
         when Mode_Object_First =>
            Lemma_Unfold_Object_First
              (Input, Open_Stack (Old_Depth).Start_Byte + 1, Old_P,
               Max_Depth - Old_Depth, Check_Dup);
         when Mode_After_Value =>
            if Open_Stack (Old_Depth).Kind = Container_Array then
               Lemma_Unfold_Array_After (Input, Old_P, Max_Depth - Old_Depth, Check_Dup);
            else
               Lemma_Unfold_Object_After
                 (Input, Open_Stack (Old_Depth).Start_Byte + 1, Old_P,
                  Max_Depth - Old_Depth, Check_Dup);
            end if;
         when others =>
            null;
      end case;

      Lemma_Ancestors_Pop
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Open_Stack, Key_Stack, Spec_Stack, Old_Depth,
         Max_Depth, Check_Dup, Doc_End, Doc_Toks);
   end Lemma_Complete_Close_Container;

   procedure Lemma_Complete_Object_Skip
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Old_P      : Byte_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Depth      : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
      pragma Unreferenced (Tape, Tape_Len, Key_Stack, Spec_Stack, Doc_End, Doc_Toks);
   begin
      if not Doc_Valid then
         return;
      end if;

      Lemma_Skip_Ws_Unique (Input, Old_P, Pos);
      if Mode = Mode_Object_First then
         Lemma_Unfold_Object_First
           (Input, Open_Stack (Depth).Start_Byte + 1, Old_P,
            Max_Depth - Depth, Check_Dup);
         if Input (Pos) /= 16#7D# then
            Lemma_Skip_Ws_Unique (Input, Pos, Pos);
            Lemma_Unfold_Object_Member
              (Input, Open_Stack (Depth).Start_Byte + 1, Pos,
               Max_Depth - Depth, Check_Dup);
         end if;
      else
         Lemma_Unfold_Object_Member
           (Input, Open_Stack (Depth).Start_Byte + 1, Old_P,
            Max_Depth - Depth, Check_Dup);
      end if;
   end Lemma_Complete_Object_Skip;

   procedure Lemma_Complete_Object_Key_Info
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Old_P      : Byte_Count;
      Key_Pos    : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Depth      : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count;
      End_Q      : out Byte_Count;
      Colon_P    : out Byte_Count)
   is
      pragma Unreferenced (Spec_Stack, Doc_End, Doc_Toks);
   begin
      End_Q   := 0;
      Colon_P := 0;
      if not Doc_Valid then
         return;
      end if;

      declare
         Obj_S : constant Byte_Count  := Open_Stack (Depth).Start_Byte + 1;
         Rem_D : constant Depth_Range := Max_Depth - Depth;
      begin
         Lemma_Skip_Ws_Unique (Input, Old_P, Key_Pos);
         if Mode = Mode_Object_First then
            Lemma_Unfold_Object_First (Input, Obj_S, Old_P, Rem_D, Check_Dup);
            Lemma_Skip_Ws_Unique (Input, Key_Pos, Key_Pos);
            Lemma_Unfold_Object_Member (Input, Obj_S, Key_Pos, Rem_D, Check_Dup);
            if Check_Dup then
               Lemma_Chain_Empty (Input, Tape, Tape_Len, Obj_S, Key_Pos, Rem_D);
            end if;
         else
            Lemma_Unfold_Object_Member (Input, Obj_S, Old_P, Rem_D, Check_Dup);
         end if;

         declare
            K : constant Spec_String_Result := Spec_Scan_String (Input, Key_Pos);
            C : constant Byte_Count         := Skip_Ws (Input, K.End_Pos);
         begin
            End_Q   := (Key_Pos + 1) + K.Inner_Len;
            Colon_P := C;
            if Check_Dup then
               Lemma_Not_In_Spec_Prefix_Implies_Key_Not_In_Chain
                 (Input, Tape, Tape_Len, Key_Stack (Depth).Last_Key_Idx,
                  Obj_S, Key_Pos, Rem_D, K.Inner_Start, K.Inner_Len);
            end if;
         end;
      end;
   end Lemma_Complete_Object_Key_Info;

   procedure Lemma_Complete_Object_Key_Done
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Old_P      : Byte_Count;
      Key_Pos    : Byte_Index;
      Key_End    : Byte_Count;
      Colon_P    : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Old    : Key_Stack_Array;
      Key_New    : Key_Stack_Array;
      Spec_Stack : in out Spec_Stack_Array;
      Depth      : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
   begin
      if not Doc_Valid then
         return;
      end if;

      declare
         Obj_S : constant Byte_Count  := Open_Stack (Depth).Start_Byte + 1;
         Rem_D : constant Depth_Range := Max_Depth - Depth;
      begin
         Lemma_Skip_Ws_Unique (Input, Old_P, Key_Pos);
         if Mode = Mode_Object_First then
            Lemma_Unfold_Object_First (Input, Obj_S, Old_P, Rem_D, Check_Dup);
            Lemma_Skip_Ws_Unique (Input, Key_Pos, Key_Pos);
            Lemma_Unfold_Object_Member (Input, Obj_S, Key_Pos, Rem_D, Check_Dup);
            if Check_Dup then
               Lemma_Prefix_Reachable_Empty (Input, Obj_S, Key_Pos, Rem_D);
               Lemma_Chain_Empty (Input, Tape_Old, Old_Len, Obj_S, Key_Pos, Rem_D);
            end if;
         else
            Lemma_Unfold_Object_Member (Input, Obj_S, Old_P, Rem_D, Check_Dup);
         end if;

         Lemma_Spec_Scan_String_Complete (Input, Key_Pos, Key_End - 1);
         Lemma_Skip_Ws_Unique (Input, Key_End, Colon_P);
         Lemma_Parse_Value_Matches_Syntax (Input, Colon_P + 1, Rem_D, Check_Dup);

         declare
            V        : constant Spec_Result      :=
              Spec_Parse_Value (Input, Colon_P + 1, Rem_D, Check_Dup);
            R2       : constant Spec_Result      :=
              Spec_Object_After (Input, Obj_S, V.End_Pos, Rem_D, Check_Dup);
            Spec_Old : constant Spec_Stack_Array := Spec_Stack;
         begin
            Spec_Stack (Depth).Child_End       := V.End_Pos;
            Spec_Stack (Depth).Tail_Toks       := R2.Tokens;
            Spec_Stack (Depth).Prefix_Stop     := Key_Pos;
            Spec_Stack (Depth).Pending_Key_End := Key_End;
            Spec_Stack (Depth).Pending_Colon   := Colon_P;

            if Check_Dup then
               Lemma_Chain_Frame
                 (Input, Tape_Old, Tape_New, Old_Len, New_Len,
                  Key_Old (Depth).Last_Key_Idx, Obj_S, Key_Pos, Rem_D);
               Lemma_Make_Object_Pending_Valid
                 (Input, Tape_New, New_Len, Obj_S, Old_Len,
                  Spec_Stack (Depth), Rem_D);
            end if;

            Lemma_Ancestors_Preserve
              (Input, Tape_Old, Tape_New, Old_Len, New_Len,
               Open_Stack, Key_Old, Key_New, Spec_Old, Spec_Stack,
               Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
         end;
      end;
   end Lemma_Complete_Object_Key_Done;

   procedure Lemma_Complete_Value_Skip
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Old_P      : Byte_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : Spec_Stack_Array;
      Depth      : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count;
      End_Val    : out Byte_Count)
   is
      pragma Unreferenced (Tape, Tape_Len, Open_Stack, Key_Stack, Spec_Stack,
                           Doc_End, Doc_Toks);
   begin
      End_Val := 0;
      if not Doc_Valid then
         return;
      end if;

      Lemma_Skip_Ws_Unique (Input, Old_P, Pos);
      if Mode = Mode_Array_First then
         Lemma_Unfold_Array_First (Input, Old_P, Max_Depth - Depth, Check_Dup);
         if Input (Pos) = 16#5D# then
            return;
         end if;
         Lemma_Skip_Ws_Unique (Input, Pos, Pos);
         Lemma_Unfold_Value (Input, Pos, Max_Depth - Depth, Check_Dup);
      else
         Lemma_Unfold_Value (Input, Old_P, Max_Depth - Depth, Check_Dup);
      end if;

      if Input (Pos) = 16#6E# or else Input (Pos) = 16#74# then
         End_Val := Pos + 4;
      elsif Input (Pos) = 16#66# then
         End_Val := Pos + 5;
      elsif Input (Pos) = 16#22# then
         End_Val := Spec_Scan_String (Input, Pos).End_Pos;
      elsif Input (Pos) = 16#2D# or else Is_Digit (Input (Pos)) then
         End_Val := Spec_Scan_Number (Input, Pos).End_Pos;
      end if;
   end Lemma_Complete_Value_Skip;

   procedure Lemma_Complete_Open_Container
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Old_P      : Byte_Count;
      Byte_Pos   : Byte_Index;
      Open_Old   : Open_Stack_Array;
      Open_New   : Open_Stack_Array;
      Key_Old    : Key_Stack_Array;
      Key_New    : Key_Stack_Array;
      Spec_Stack : in out Spec_Stack_Array;
      Old_Depth  : Depth_Range;
      Mode       : Spec_Mode;
      CKind      : Container_Kind;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
      pragma Unreferenced (CKind);
      Val_Start : Byte_Count := Old_P;
   begin
      if not Doc_Valid then
         return;
      end if;

      Lemma_Skip_Ws_Unique (Input, Old_P, Byte_Pos);
      if Mode = Mode_Array_First then
         Lemma_Unfold_Array_First (Input, Old_P, Max_Depth - Old_Depth, Check_Dup);
         Val_Start := Byte_Pos;
         Lemma_Skip_Ws_Unique (Input, Byte_Pos, Byte_Pos);
         declare
            Rem_D    : constant Depth_Range      := Max_Depth - Old_Depth;
            V        : constant Spec_Result      :=
              Spec_Parse_Value (Input, Byte_Pos, Rem_D, Check_Dup);
            A        : constant Spec_Result      :=
              Spec_Array_After (Input, V.End_Pos, Rem_D, Check_Dup);
            Spec_Old : constant Spec_Stack_Array := Spec_Stack;
         begin
            Spec_Stack (Old_Depth).Child_End := V.End_Pos;
            Spec_Stack (Old_Depth).Tail_Toks := A.Tokens;
            Lemma_Ancestors_Preserve
              (Input, Tape_Old, Tape_Old, Old_Len, Old_Len,
               Open_Old, Key_Old, Key_Old, Spec_Old, Spec_Stack,
               Old_Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
         end;
      end if;

      Lemma_Unfold_Value (Input, Val_Start, Max_Depth - Old_Depth, Check_Dup);
      declare
         V        : constant Spec_Result      :=
           Spec_Parse_Value (Input, Val_Start, Max_Depth - Old_Depth, Check_Dup);
         Spec_Old : constant Spec_Stack_Array := Spec_Stack;
      begin
         Spec_Stack (Old_Depth + 1).Frame_End := V.End_Pos;
         Spec_Stack (Old_Depth + 1).After_Sum :=
           (if Old_Depth = 0 then 0
            else Spec_Old (Old_Depth).Tail_Toks + Spec_Old (Old_Depth).After_Sum);
         Lemma_Ancestors_Push
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Open_Old, Open_New, Key_Old, Key_New, Spec_Old, Spec_Stack,
            Old_Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks, V.End_Pos);
      end;
   end Lemma_Complete_Open_Container;

   procedure Lemma_Complete_Append_Primitive
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Old_P      : Byte_Count;
      Val_Pos    : Byte_Index;
      Next_Pos   : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      Spec_Stack : in out Spec_Stack_Array;
      Depth      : Depth_Range;
      Mode       : Spec_Mode;
      Max_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Doc_Valid  : Boolean;
      Doc_End    : Byte_Count;
      Doc_Toks   : Byte_Count)
   is
      Val_Start : Byte_Count := Old_P;
   begin
      if not Doc_Valid then
         return;
      end if;

      Lemma_Skip_Ws_Unique (Input, Old_P, Val_Pos);
      if Mode = Mode_Array_First then
         Lemma_Unfold_Array_First (Input, Old_P, Max_Depth - Depth, Check_Dup);
         Val_Start := Val_Pos;
         Lemma_Skip_Ws_Unique (Input, Val_Pos, Val_Pos);
         declare
            Rem_D    : constant Depth_Range      := Max_Depth - Depth;
            V        : constant Spec_Result      :=
              Spec_Parse_Value (Input, Val_Pos, Rem_D, Check_Dup);
            A        : constant Spec_Result      :=
              Spec_Array_After (Input, V.End_Pos, Rem_D, Check_Dup);
            Spec_Old : constant Spec_Stack_Array := Spec_Stack;
         begin
            Spec_Stack (Depth).Child_End := V.End_Pos;
            Spec_Stack (Depth).Tail_Toks := A.Tokens;
            Lemma_Ancestors_Preserve
              (Input, Tape_Old, Tape_Old, Old_Len, Old_Len,
               Open_Stack, Key_Stack, Key_Stack, Spec_Old, Spec_Stack,
               Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
         end;
      end if;

      Lemma_Unfold_Value (Input, Val_Start, Max_Depth - Depth, Check_Dup);
      if Input (Val_Pos) = 16#22# then
         Lemma_Spec_Scan_String_Complete (Input, Val_Pos, Next_Pos - 1);
      elsif Input (Val_Pos) = 16#2D# or else Is_Digit (Input (Val_Pos)) then
         Lemma_Spec_Scan_Number_Complete (Input, Val_Pos, Next_Pos);
      end if;

      Lemma_Ancestors_Preserve
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Open_Stack, Key_Stack, Key_Stack, Spec_Stack, Spec_Stack,
         Depth, Max_Depth, Check_Dup, Doc_End, Doc_Toks);
      if Depth >= 1
         and then Open_Stack (Depth).Kind = Container_Object
         and then Check_Dup
      then
         Lemma_Object_Pending_Frame
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Open_Stack (Depth).Start_Byte + 1,
            Key_Stack (Depth).Last_Key_Idx,
            Spec_Stack (Depth),
            Max_Depth - Depth);
      end if;
   end Lemma_Complete_Append_Primitive;

end Spark_Json.Completeness_Model;
