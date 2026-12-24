pragma SPARK_Mode (On);

with Spark_Json.Grammar_Spec;
with Spark_Json.Numbers;
with Spark_Json.Parser_State;
with Spark_Json.Proof_Model;
with Spark_Json.Strings;

--  Pure Ghost continuation stack and object-key-prefix equivalence lemmas
--  connecting Spark_Json.Parser's iterative state machine to the standalone
--  RFC 8259 recursive-descent specification in Spark_Json.Grammar_Spec.
--
--  Kept completely separate from Spark_Json.Parser_State so Parser_State's
--  soundness proofs incur zero extra SMT axioms and the compiled static
--  archive incurs zero runtime code size overhead (all entities are Ghost).
package Spark_Json.Completeness_Model
  with Pure, No_Elaboration_Code_All, Ghost
is
   use Grammar_Spec;
   use Parser_State;
   use Proof_Model;

   type Spec_Frame is record
      Child_End       : Byte_Count := 0;
      Frame_End       : Byte_Count := 0;
      Tail_Toks       : Byte_Count := 0;
      After_Sum       : Byte_Count := 0;
      Prefix_Stop     : Byte_Count := 0;
      Pending_Key_End : Byte_Count := 0;
      Pending_Colon   : Byte_Count := 0;
   end record;

   type Spec_Stack_Array is array (1 .. Max_Nesting_Depth) of Spec_Frame;

   type Spec_Mode is
     (Mode_Value,
      Mode_Array_First,
      Mode_Object_First,
      Mode_Object_Key,
      Mode_After_Value);

   --  Encapsulated parser completeness invariant (body hidden in package body
   --  so Spark_Json.Parser never sees Grammar_Spec or Spec_Stack axioms).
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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Pos <= Input'Length
                               and then Depth <= Max_Depth
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length;

   --  Every key node reachable from Chain_Hd in Tape appears in
   --  Grammar_Spec.Spec_Key_In_Prefix (Input, Obj_Start, Stop_P, Rem_Depth, ...).
   --  Completed in the package body so recursive axioms do not leak to Parser.
   function Chain_In_Spec_Prefix
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Chain_Hd  : Link_Index;
      Obj_Start : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Subprogram_Variant     =>
       (Decreases => (if Chain_Hd = No_Link then 0 else Chain_Hd + 1)),
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Obj_Start <= Stop_P
                               and then Stop_P <= Input'Length
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key));

   --  Invariant on an object frame whose latest key has been parsed at
   --  Frame.Prefix_Stop, followed by ':' at Frame.Pending_Colon and a value
   --  ending at Frame.Child_End, while all earlier keys lie in Obj_Start .. Prefix_Stop.
   function Object_Pending_Valid
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Last_Key  : Link_Index;
      Frame     : Spec_Frame;
      Rem_Depth : Depth_Range) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Obj_Start <= Input'Length;

   --  Continuation invariant across all strict ancestor frames 1 .. Depth - 1
   --  plus the Frame_End / After_Sum link of the active top frame Depth.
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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth <= Max_Depth
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length;

   procedure Lemma_Chain_Empty
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Stop_P    : Byte_Count;
      Rem_Depth : Depth_Range)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Obj_Start <= Stop_P
                               and then Stop_P <= Input'Length,
     Post                   => Chain_In_Spec_Prefix
                                 (Input, Tape, Tape_Len, No_Link,
                                  Obj_Start, Stop_P, Rem_Depth);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     =>
       (Decreases => (if Chain_Hd = No_Link then 0 else Chain_Hd + 1)),
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then Obj_Start <= Stop_P
                               and then Stop_P <= Input'Length
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Old_Len
                                     and then Tape_Old (Chain_Hd).Kind = Tok_Key))
                               and then Chain_In_Spec_Prefix
                                          (Input, Tape_Old, Old_Len, Chain_Hd,
                                           Obj_Start, Stop_P, Rem_Depth),
     Post                   => Chain_In_Spec_Prefix
                                 (Input, Tape_New, New_Len, Chain_Hd,
                                  Obj_Start, Stop_P, Rem_Depth);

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
                               and then Obj_Start <= Stop_P
                               and then Stop_P <= Input'Length
                               and then Key_S <= Input'Length
                               and then Key_L <= Input'Length - Key_S
                               and then Strings.Is_Valid_Json_String (Input, Key_S, Key_L)
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key))
                               and then Chain_In_Spec_Prefix
                                          (Input, Tape, Tape_Len, Chain_Hd,
                                           Obj_Start, Stop_P, Rem_Depth)
                               and then not Spec_Key_In_Prefix
                                              (Input, Obj_Start, Stop_P,
                                               Rem_Depth, Key_S, Key_L),
     Post                   => Key_Not_In_Chain
                                 (Input, Tape, Tape_Len, Chain_Hd, Key_S, Key_L);

   procedure Lemma_Make_Object_Pending_Valid
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Obj_Start : Byte_Count;
      Last_Key  : Tape_Index;
      Frame     : Spec_Frame;
      Rem_Depth : Depth_Range)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Obj_Start <= Frame.Prefix_Stop
                               and then Frame.Prefix_Stop < Input'Length
                               and then Spec_Prefix_Reachable
                                          (Input, Obj_Start, Frame.Prefix_Stop, Rem_Depth)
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
                               and then Spec_Scan_String (Input, Frame.Prefix_Stop).End_Pos =
                                          Frame.Pending_Key_End
                               and then Frame.Pending_Key_End <= Input'Length
                               and then Frame.Pending_Colon < Input'Length
                               and then Frame.Pending_Colon = Skip_Ws (Input, Frame.Pending_Key_End)
                               and then Input (Frame.Pending_Colon) = 16#3A#
                               and then Spec_Syntax_Value
                                          (Input, Frame.Pending_Colon + 1, Rem_Depth).Valid
                               and then Spec_Syntax_Value
                                          (Input, Frame.Pending_Colon + 1, Rem_Depth).End_Pos =
                                          Frame.Child_End,
     Post                   => Object_Pending_Valid
                                 (Input, Tape, Tape_Len, Obj_Start, Last_Key, Frame, Rem_Depth);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then Obj_Start <= Input'Length
                               and then Object_Pending_Valid
                                          (Input, Tape_Old, Old_Len, Obj_Start,
                                           Last_Key, Frame, Rem_Depth),
     Post                   => Object_Pending_Valid
                                 (Input, Tape_New, New_Len, Obj_Start,
                                  Last_Key, Frame, Rem_Depth);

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Obj_Start <= Input'Length
                               and then Object_Pending_Valid
                                          (Input, Tape, Tape_Len, Obj_Start,
                                           Last_Key, Frame, Rem_Depth)
                               and then Frame.Child_End <= Input'Length
                               and then Comma_P < Input'Length
                               and then Comma_P = Skip_Ws (Input, Frame.Child_End)
                               and then Input (Comma_P) = 16#2C#
                               and then Stop_New = Skip_Ws (Input, Comma_P + 1),
     Post                   => Obj_Start <= Stop_New
                               and then Stop_New <= Input'Length
                               and then Spec_Prefix_Reachable
                                          (Input, Obj_Start, Stop_New, Rem_Depth)
                               and then Last_Key < Tape_Len
                               and then Tape (Last_Key).Kind = Tok_Key
                               and then Chain_In_Spec_Prefix
                                          (Input, Tape, Tape_Len, Last_Key,
                                           Obj_Start, Stop_New, Rem_Depth);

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length,
     Post                   => Ancestors_Valid
                                 (Input, Tape, 0, Open_Stack, Key_Stack, Spec_Stack,
                                  0, Max_Depth, Check_Dup, Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Depth <= Max_Depth
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all D in 1 .. Depth - 1 =>
                                    Key_New (D) = Key_Old (D)
                                    and then Spec_New (D) = Spec_Old (D))
                               and then
                                 (if Depth >= 1 then
                                    Spec_New (Depth).Frame_End = Spec_Old (Depth).Frame_End
                                    and then Spec_New (Depth).After_Sum =
                                               Spec_Old (Depth).After_Sum)
                               and then Ancestors_Valid
                                          (Input, Tape_Old, Old_Len, Open_Stack, Key_Old,
                                           Spec_Old, Depth, Max_Depth, Check_Dup,
                                           Doc_End, Doc_Toks),
     Post                   => Ancestors_Valid
                                 (Input, Tape_New, New_Len, Open_Stack, Key_New,
                                  Spec_New, Depth, Max_Depth, Check_Dup,
                                  Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Old_Depth < Max_Depth
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Child_End <= Input'Length
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all D in 1 .. Old_Depth =>
                                    Open_New (D) = Open_Old (D)
                                    and then Key_New (D) = Key_Old (D)
                                    and then Spec_New (D) = Spec_Old (D))
                               and then Ancestors_Valid
                                          (Input, Tape_Old, Old_Len, Open_Old, Key_Old,
                                           Spec_Old, Old_Depth, Max_Depth, Check_Dup,
                                           Doc_End, Doc_Toks)
                               and then
                                 (if Old_Depth = 0 then
                                    Child_End = Doc_End
                                    and then Spec_New (1).Frame_End = Doc_End
                                    and then Spec_New (1).After_Sum = 0
                                  else
                                    Open_Old (Old_Depth).Start_Byte < Input'Length
                                    and then Spec_Old (Old_Depth).Child_End = Child_End
                                    and then Spec_Old (Old_Depth).Tail_Toks <=
                                               Doc_Toks - Spec_Old (Old_Depth).After_Sum
                                    and then Spec_New (Old_Depth + 1).Frame_End = Child_End
                                    and then Spec_New (Old_Depth + 1).After_Sum =
                                               Spec_Old (Old_Depth).Tail_Toks
                                               + Spec_Old (Old_Depth).After_Sum
                                    and then
                                      (if Open_Old (Old_Depth).Kind = Container_Array then
                                         Spec_Array_After
                                           (Input, Child_End,
                                            Max_Depth - Old_Depth, Check_Dup).Valid
                                         and then
                                           Spec_Array_After
                                             (Input, Child_End,
                                              Max_Depth - Old_Depth, Check_Dup).End_Pos =
                                             Spec_Old (Old_Depth).Frame_End
                                         and then
                                           Spec_Array_After
                                             (Input, Child_End,
                                              Max_Depth - Old_Depth, Check_Dup).Tokens =
                                             Spec_Old (Old_Depth).Tail_Toks
                                       else
                                         Open_Old (Old_Depth).Start_Byte + 1 <= Child_End
                                         and then
                                           Spec_Object_After
                                             (Input, Open_Old (Old_Depth).Start_Byte + 1,
                                              Child_End,
                                              Max_Depth - Old_Depth, Check_Dup).Valid
                                         and then
                                           Spec_Object_After
                                             (Input, Open_Old (Old_Depth).Start_Byte + 1,
                                              Child_End,
                                              Max_Depth - Old_Depth, Check_Dup).End_Pos =
                                             Spec_Old (Old_Depth).Frame_End
                                         and then
                                           Spec_Object_After
                                             (Input, Open_Old (Old_Depth).Start_Byte + 1,
                                              Child_End,
                                              Max_Depth - Old_Depth, Check_Dup).Tokens =
                                             Spec_Old (Old_Depth).Tail_Toks
                                         and then
                                           (if Check_Dup then
                                              Object_Pending_Valid
                                                (Input, Tape_Old, Old_Len,
                                                 Open_Old (Old_Depth).Start_Byte + 1,
                                                 Key_Old (Old_Depth).Last_Key_Idx,
                                                 Spec_Old (Old_Depth),
                                                 Max_Depth - Old_Depth)))),
     Post                   => Ancestors_Valid
                                 (Input, Tape_New, New_Len, Open_New, Key_New,
                                  Spec_New, Old_Depth + 1, Max_Depth, Check_Dup,
                                  Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Old_Depth >= 1
                               and then Old_Depth <= Max_Depth
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then Ancestors_Valid
                                          (Input, Tape_Old, Old_Len, Open_Stack, Key_Stack,
                                           Spec_Stack, Old_Depth, Max_Depth, Check_Dup,
                                           Doc_End, Doc_Toks),
     Post                   => Ancestors_Valid
                                 (Input, Tape_New, New_Len, Open_Stack, Key_Stack,
                                  Spec_Stack, Old_Depth - 1, Max_Depth, Check_Dup,
                                  Doc_End, Doc_Toks)
                               and then
                                 (if Old_Depth = 1 then
                                    Spec_Stack (1).Frame_End = Doc_End
                                    and then Spec_Stack (1).After_Sum = 0
                                  else
                                    Open_Stack (Old_Depth - 1).Start_Byte < Input'Length
                                    and then Spec_Stack (Old_Depth).Frame_End =
                                               Spec_Stack (Old_Depth - 1).Child_End
                                    and then Spec_Stack (Old_Depth).After_Sum =
                                               Spec_Stack (Old_Depth - 1).Tail_Toks
                                               + Spec_Stack (Old_Depth - 1).After_Sum
                                    and then Spec_Stack (Old_Depth - 1).Child_End <= Input'Length
                                    and then
                                      (if Open_Stack (Old_Depth - 1).Kind = Container_Array then
                                         Spec_Array_After
                                           (Input, Spec_Stack (Old_Depth - 1).Child_End,
                                            Max_Depth - (Old_Depth - 1), Check_Dup).Valid
                                         and then
                                           Spec_Array_After
                                             (Input, Spec_Stack (Old_Depth - 1).Child_End,
                                              Max_Depth - (Old_Depth - 1), Check_Dup).End_Pos =
                                             Spec_Stack (Old_Depth - 1).Frame_End
                                         and then
                                           Spec_Array_After
                                             (Input, Spec_Stack (Old_Depth - 1).Child_End,
                                              Max_Depth - (Old_Depth - 1), Check_Dup).Tokens =
                                             Spec_Stack (Old_Depth - 1).Tail_Toks
                                       else
                                         Open_Stack (Old_Depth - 1).Start_Byte + 1 <=
                                           Spec_Stack (Old_Depth - 1).Child_End
                                         and then
                                           Spec_Object_After
                                             (Input,
                                              Open_Stack (Old_Depth - 1).Start_Byte + 1,
                                              Spec_Stack (Old_Depth - 1).Child_End,
                                              Max_Depth - (Old_Depth - 1), Check_Dup).Valid
                                         and then
                                           Spec_Object_After
                                             (Input,
                                              Open_Stack (Old_Depth - 1).Start_Byte + 1,
                                              Spec_Stack (Old_Depth - 1).Child_End,
                                              Max_Depth - (Old_Depth - 1), Check_Dup).End_Pos =
                                             Spec_Stack (Old_Depth - 1).Frame_End
                                         and then
                                           Spec_Object_After
                                             (Input,
                                              Open_Stack (Old_Depth - 1).Start_Byte + 1,
                                              Spec_Stack (Old_Depth - 1).Child_End,
                                              Max_Depth - (Old_Depth - 1), Check_Dup).Tokens =
                                             Spec_Stack (Old_Depth - 1).Tail_Toks
                                         and then
                                           (if Check_Dup then
                                              Object_Pending_Valid
                                                (Input, Tape_New, New_Len,
                                                 Open_Stack (Old_Depth - 1).Start_Byte + 1,
                                                 Key_Stack (Old_Depth - 1).Last_Key_Idx,
                                                 Spec_Stack (Old_Depth - 1),
                                                 Max_Depth - (Old_Depth - 1)))));

   --  High-level atomic completeness transition lemmas for Spark_Json.Parser.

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Valid_Key_Links (Input, Tape, 0)
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Doc_Valid =
                                          Is_Valid_Json_Document (Input, Max_Depth, Check_Dup)
                               and then
                                 (if Doc_Valid then
                                    Doc_End = Document_End_Pos (Input, Max_Depth, Check_Dup)
                                    and then Doc_Toks =
                                               Document_Token_Count
                                                 (Input, Max_Depth, Check_Dup)),
     Post                   => Complete_Valid
                                 (Input, Tape, 0, 0, Open_Stack, Key_Stack, Spec_Stack,
                                  0, Mode_Value, Max_Depth, Check_Dup,
                                  Doc_Valid, Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then End_Of_Value <= Pos
                               and then Pos <= Input'Length
                               and then All_Whitespace (Input, End_Of_Value, Pos)
                               and then (Pos = Input'Length
                                         or else not Is_Whitespace (Input (Pos)))
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape, Tape_Len, End_Of_Value,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           0, Mode_After_Value, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => (if Doc_Valid then
                                  Pos = Input'Length
                                  and then End_Of_Value = Doc_End
                                  and then Tape_Len = Doc_Toks);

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Depth <= Max_Depth
                               and then Old_P <= Pos
                               and then Pos <= Input'Length
                               and then All_Whitespace (Input, Old_P, Pos)
                               and then (Pos = Input'Length
                                         or else not Is_Whitespace (Input (Pos)))
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape, Tape_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Depth, Mode_After_Value, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => (if Doc_Valid then
                                  Pos < Input'Length
                                  and then Tape_Len < Doc_Toks
                                  and then
                                    (if Open_Stack (Depth).Kind = Container_Array then
                                       Input (Pos) in 16#2C# | 16#5D#
                                     else
                                       Input (Pos) in 16#2C# | 16#7D#));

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Depth <= Max_Depth
                               and then Old_P <= Comma_P
                               and then Comma_P < Input'Length
                               and then All_Whitespace (Input, Old_P, Comma_P)
                               and then Input (Comma_P) = 16#2C#
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape, Tape_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Depth, Mode_After_Value, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => Complete_Valid
                                 (Input, Tape, Tape_Len, Comma_P + 1,
                                  Open_Stack, Key_Stack, Spec_Stack, Depth,
                                  (if Open_Stack (Depth).Kind = Container_Array then
                                     Mode_Value
                                   else
                                     Mode_Object_Key),
                                  Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then New_Len = Old_Len + 1
                               and then Old_Depth >= 1
                               and then Old_Depth <= Max_Depth
                               and then Mode in Mode_After_Value | Mode_Array_First | Mode_Object_First
                               and then (if Mode = Mode_Array_First then
                                           Open_Stack (Old_Depth).Kind = Container_Array)
                               and then (if Mode = Mode_Object_First then
                                           Open_Stack (Old_Depth).Kind = Container_Object)
                               and then Old_P <= Close_Byte
                               and then Close_Byte < Input'Length
                               and then All_Whitespace (Input, Old_P, Close_Byte)
                               and then Input (Close_Byte) =
                                          (if Open_Stack (Old_Depth).Kind = Container_Array then
                                             16#5D#
                                           else
                                             16#7D#)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then Tape_Initialized (Tape_Old, Old_Len)
                               and then (if Old_Depth >= 2 then
                                           Open_Stack (Old_Depth - 1).Start_Byte < Close_Byte + 1)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape_Old, Old_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Old_Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => Complete_Valid
                                 (Input, Tape_New, New_Len, Close_Byte + 1,
                                  Open_Stack, Key_Stack, Spec_Stack,
                                  Old_Depth - 1, Mode_After_Value, Max_Depth, Check_Dup,
                                  Doc_Valid, Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Depth <= Max_Depth
                               and then Open_Stack (Depth).Kind = Container_Object
                               and then Mode in Mode_Object_First | Mode_Object_Key
                               and then Old_P <= Pos
                               and then Pos <= Input'Length
                               and then All_Whitespace (Input, Old_P, Pos)
                               and then (Pos = Input'Length
                                         or else not Is_Whitespace (Input (Pos)))
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape, Tape_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => (if Doc_Valid then
                                  Pos < Input'Length
                                  and then Tape_Len < Doc_Toks
                                  and then
                                    (if Mode = Mode_Object_First then
                                       Input (Pos) in 16#7D# | 16#22#
                                     else
                                       Input (Pos) = 16#22#));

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Depth <= Max_Depth
                               and then Open_Stack (Depth).Kind = Container_Object
                               and then Mode in Mode_Object_First | Mode_Object_Key
                               and then Old_P <= Key_Pos
                               and then Key_Pos < Input'Length
                               and then All_Whitespace (Input, Old_P, Key_Pos)
                               and then Input (Key_Pos) = 16#22#
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape, Tape_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => (if Doc_Valid then
                                  End_Q in Key_Pos + 1 .. Input'Length - 1
                                  and then Input (End_Q) = 16#22#
                                  and then Strings.Is_Valid_Json_String
                                             (Input, Key_Pos + 1, End_Q - (Key_Pos + 1))
                                  and then Colon_P in End_Q + 1 .. Input'Length - 1
                                  and then All_Whitespace (Input, End_Q + 1, Colon_P)
                                  and then Input (Colon_P) = 16#3A#
                                  and then
                                    (if Check_Dup then
                                       Valid_Key_Links (Input, Tape, Tape_Len)
                                       and then
                                         (Key_Stack (Depth).Last_Key_Idx = No_Link
                                          or else
                                            (Key_Stack (Depth).Last_Key_Idx < Tape_Len
                                             and then
                                               Tape (Key_Stack (Depth).Last_Key_Idx).Kind =
                                                 Tok_Key))
                                       and then Key_Not_In_Chain
                                                  (Input, Tape, Tape_Len,
                                                   Key_Stack (Depth).Last_Key_Idx,
                                                   Key_Pos + 1, End_Q - (Key_Pos + 1))));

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then New_Len = Old_Len + 1
                               and then Depth >= 1
                               and then Depth <= Max_Depth
                               and then Open_Stack (Depth).Kind = Container_Object
                               and then Mode in Mode_Object_First | Mode_Object_Key
                               and then Old_P <= Key_Pos
                               and then Key_Pos < Input'Length
                               and then All_Whitespace (Input, Old_P, Key_Pos)
                               and then Input (Key_Pos) = 16#22#
                               and then Key_End >= Key_Pos + 2
                               and then Key_End <= Colon_P
                               and then Colon_P < Input'Length
                               and then Input (Key_End - 1) = 16#22#
                               and then Strings.Is_Valid_Json_String
                                          (Input, Key_Pos + 1, (Key_End - 1) - (Key_Pos + 1))
                               and then All_Whitespace (Input, Key_End, Colon_P)
                               and then Input (Colon_P) = 16#3A#
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then Tape_Initialized (Tape_Old, Old_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all D in 1 .. Depth - 1 =>
                                    Key_New (D) = Key_Old (D))
                               and then Key_New (Depth).Last_Key_Idx = Old_Len
                               and then Tape_New (Old_Len)'Initialized
                               and then Tape_New (Old_Len).Kind = Tok_Key
                               and then Tape_New (Old_Len).Start_Pos = Key_Pos + 1
                               and then Tape_New (Old_Len).Length =
                                          (Key_End - 1) - (Key_Pos + 1)
                               and then Tape_New (Old_Len).Link =
                                          Key_Old (Depth).Last_Key_Idx
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape_Old, Old_Len, Old_P,
                                           Open_Stack, Key_Old, Spec_Stack,
                                           Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => Complete_Valid
                                 (Input, Tape_New, New_Len, Colon_P + 1,
                                  Open_Stack, Key_New, Spec_Stack,
                                  Depth, Mode_Value, Max_Depth, Check_Dup,
                                  Doc_Valid, Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth <= Max_Depth
                               and then Mode in Mode_Value | Mode_Array_First
                               and then (if Mode = Mode_Array_First then
                                           Depth >= 1
                                           and then Open_Stack (Depth).Kind = Container_Array)
                               and then Old_P <= Pos
                               and then Pos <= Input'Length
                               and then All_Whitespace (Input, Old_P, Pos)
                               and then (Pos = Input'Length
                                         or else not Is_Whitespace (Input (Pos)))
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape, Tape_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => (if Doc_Valid then
                                  Pos < Input'Length
                                  and then Tape_Len < Doc_Toks
                                  and then
                                    (if Mode = Mode_Array_First
                                       and then Input (Pos) = 16#5D#
                                     then
                                       True
                                     else
                                       Input (Pos) in 16#22# | 16#2D# | 16#30# .. 16#39#
                                                    | 16#5B# | 16#66# | 16#6E# | 16#74#
                                                    | 16#7B#
                                       and then
                                         (if Input (Pos) in 16#5B# | 16#7B# then
                                            Depth < Max_Depth
                                          elsif Input (Pos) = 16#6E# then
                                            Is_Null_Bytes (Input, Pos)
                                            and then End_Val = Pos + 4
                                          elsif Input (Pos) = 16#74# then
                                            Is_True_Bytes (Input, Pos)
                                            and then End_Val = Pos + 4
                                          elsif Input (Pos) = 16#66# then
                                            Is_False_Bytes (Input, Pos)
                                            and then End_Val = Pos + 5
                                          elsif Input (Pos) = 16#22# then
                                            End_Val in Pos + 2 .. Input'Length
                                            and then Input (End_Val - 1) = 16#22#
                                            and then Strings.Is_Valid_Json_String
                                                       (Input, Pos + 1,
                                                        (End_Val - 1) - (Pos + 1))
                                          else
                                            End_Val in Pos + 1 .. Input'Length
                                            and then Numbers.Is_Valid_Json_Number
                                                       (Input, Pos, End_Val - Pos)
                                            and then (End_Val = Input'Length
                                                      or else Is_Value_Delimiter
                                                                (Input (End_Val))))));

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then New_Len = Old_Len + 1
                               and then Old_Depth < Max_Depth
                               and then Mode in Mode_Value | Mode_Array_First
                               and then (if Mode = Mode_Array_First then
                                           Old_Depth >= 1
                                           and then Open_Old (Old_Depth).Kind = Container_Array)
                               and then Old_P <= Byte_Pos
                               and then Byte_Pos < Input'Length
                               and then All_Whitespace (Input, Old_P, Byte_Pos)
                               and then Input (Byte_Pos) =
                                          (if CKind = Container_Array then 16#5B# else 16#7B#)
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then Tape_Initialized (Tape_Old, Old_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all D in 1 .. Old_Depth =>
                                    Open_New (D) = Open_Old (D)
                                    and then Key_New (D) = Key_Old (D))
                               and then Open_New (Old_Depth + 1).Kind = CKind
                               and then Open_New (Old_Depth + 1).Start_Byte = Byte_Pos
                               and then Key_New (Old_Depth + 1).Last_Key_Idx = No_Link
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape_Old, Old_Len, Old_P,
                                           Open_Old, Key_Old, Spec_Stack,
                                           Old_Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => Complete_Valid
                                 (Input, Tape_New, New_Len, Byte_Pos + 1,
                                  Open_New, Key_New, Spec_Stack,
                                  Old_Depth + 1,
                                  (if CKind = Container_Array then Mode_Array_First
                                   else Mode_Object_First),
                                  Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);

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
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then New_Len = Old_Len + 1
                               and then Depth <= Max_Depth
                               and then Mode in Mode_Value | Mode_Array_First
                               and then (if Mode = Mode_Array_First then
                                           Depth >= 1
                                           and then Open_Stack (Depth).Kind = Container_Array)
                               and then Old_P <= Val_Pos
                               and then Val_Pos < Next_Pos
                               and then Next_Pos <= Input'Length
                               and then All_Whitespace (Input, Old_P, Val_Pos)
                               and then Input (Val_Pos) in 16#22# | 16#2D#
                                                         | 16#30# .. 16#39#
                                                         | 16#66# | 16#6E# | 16#74#
                               and then
                                 (if Doc_Valid then
                                    (if Input (Val_Pos) = 16#22# then
                                       Next_Pos >= Val_Pos + 2
                                       and then Input (Next_Pos - 1) = 16#22#
                                       and then Strings.Is_Valid_Json_String
                                                  (Input, Val_Pos + 1,
                                                   (Next_Pos - 1) - (Val_Pos + 1))
                                     elsif Input (Val_Pos) = 16#6E# then
                                       Next_Pos = Val_Pos + 4
                                     elsif Input (Val_Pos) = 16#74# then
                                       Next_Pos = Val_Pos + 4
                                     elsif Input (Val_Pos) = 16#66# then
                                       Next_Pos = Val_Pos + 5
                                     else
                                       Numbers.Is_Valid_Json_Number
                                         (Input, Val_Pos, Next_Pos - Val_Pos)
                                       and then (Next_Pos = Input'Length
                                                 or else Is_Value_Delimiter
                                                           (Input (Next_Pos)))))
                               and then Valid_Key_Links (Input, Tape_New, New_Len)
                               and then Tape_Initialized (Tape_Old, Old_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then Doc_End <= Input'Length
                               and then Doc_Toks <= Input'Length
                               and then Complete_Valid
                                          (Input, Tape_Old, Old_Len, Old_P,
                                           Open_Stack, Key_Stack, Spec_Stack,
                                           Depth, Mode, Max_Depth, Check_Dup,
                                           Doc_Valid, Doc_End, Doc_Toks),
     Post                   => Complete_Valid
                                 (Input, Tape_New, New_Len, Next_Pos,
                                  Open_Stack, Key_Stack, Spec_Stack,
                                  Depth, Mode_After_Value, Max_Depth, Check_Dup,
                                  Doc_Valid, Doc_End, Doc_Toks);

end Spark_Json.Completeness_Model;
