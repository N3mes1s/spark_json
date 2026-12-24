pragma SPARK_Mode (On);

with Spark_Json.Bloom;
with Spark_Json.Proof_Model;
with Spark_Json.Strings;

--  Encapsulated Ghost state invariants and atomic transition lemmas for
--  Spark_Json.Parser.
--
--  Separating Open_Stack (container opener positions, mutated ONLY when
--  opening a container) from Key_Stack (key chains and 128-bit Bloom filters)
--  and hiding Stack_Valid / Partial_Tape_Valid bodies in the private part
--  keeps Spark_Json.Parser's state-machine proofs completely free of nested
--  quantifier axioms, while adding zero runtime overhead (all lemmas and
--  GStack are Ghost and erased at compile time).
package Spark_Json.Parser_State
  with Pure, No_Elaboration_Code_All
is
   use Proof_Model;
   use type Bloom.Filter;

   type Container_Kind is (Container_Array, Container_Object);

   type Open_Frame is record
      Kind       : Container_Kind := Container_Array;
      Start_Tape : Tape_Index     := 0;
      Start_Byte : Byte_Index     := 0;
   end record;

   type Open_Stack_Array is array (1 .. Max_Nesting_Depth) of Open_Frame;

   type Key_Frame is record
      Last_Key_Idx : Link_Index   := No_Link;
      Key_Bloom    : Bloom.Filter := Bloom.Empty;
   end record;

   type Key_Stack_Array is array (1 .. Max_Nesting_Depth) of Key_Frame;

   type Ghost_Frame is record
      Done_End : Tape_Count := 0;
      Done_Key : Link_Index := No_Link;
      Has_Key  : Boolean    := False;
      Cur_Key  : Tape_Index := 0;
   end record
   with Ghost;

   type Ghost_Stack_Array is array (1 .. Max_Nesting_Depth) of Ghost_Frame
   with Ghost;

   function Root_Closed
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (Tape_Len >= 1
      and then Tape (0)'Initialized
      and then Is_Value_Start (Tape (0).Kind)
      and then
        (if Tape (0).Kind in Tok_Array_Start | Tok_Object_Start then
           Tape (0).Link /= No_Link
           and then Tape (0).Link > 0
           and then Tape (0).Link < Tape_Len)
      and then Next_Node (Tape, Tape_Len, 0) = Tape_Len)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Root_Span_Matches
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      First_Byte : Byte_Index) return Boolean
   is
     (Tape_Len >= 1
      and then Tape (0)'Initialized
      and then Token_In_Bounds (Input, Tape (0))
      and then Token_First_Byte (Tape (0)) = First_Byte)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Root_End_Matches
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Last_Byte : Byte_Index) return Boolean
   is
     (Tape_Len >= 1
      and then Tape (0)'Initialized
      and then Token_In_Bounds (Input, Tape (0))
      and then Token_Last_Byte (Tape (0)) = Last_Byte)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Stack_Valid
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Depth      : Depth_Range;
      Check_Dup  : Boolean) return Boolean
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Pos <= Input'Length
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Partial_Tape_Valid
     (Input             : Byte_Array;
      Tape              : Tape_Array;
      Tape_Len          : Tape_Count;
      Pos               : Byte_Count;
      Open_Stack        : Open_Stack_Array;
      Depth             : Depth_Range;
      Check_Unique_Keys : Boolean) return Boolean
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Pos <= Input'Length
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Key_Not_In_Top
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Key_Stack : Key_Stack_Array;
      Depth     : Depth_Range;
      Start_P   : Byte_Count;
      Len       : Byte_Count) return Boolean
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length
            and then Depth >= 1
            and then Start_P <= Input'Length
            and then Len <= Input'Length - Start_P
            and then Strings.Is_Valid_Json_String (Input, Start_P, Len);

   procedure Lemma_Init_Empty
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Check_Dup  : Boolean)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size,
     Post                   => Stack_Valid
                                 (Input, Tape, 0, 0,
                                  Open_Stack, Key_Stack, GStack, 0, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape, 0, 0,
                                           Open_Stack, 0, Check_Dup);

   procedure Lemma_Advance_Pos
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Old_Pos    : Byte_Count;
      New_Pos    : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Depth      : Depth_Range;
      Check_Dup  : Boolean)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Old_Pos <= New_Pos
                               and then New_Pos <= Input'Length
                               and then Stack_Valid
                                          (Input, Tape, Tape_Len, Old_Pos,
                                           Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape, Tape_Len, Old_Pos,
                                           Open_Stack, Depth, Check_Dup),
     Post                   => Stack_Valid
                                 (Input, Tape, Tape_Len, New_Pos,
                                  Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape, Tape_Len, New_Pos,
                                           Open_Stack, Depth, Check_Dup);

   procedure Lemma_Extract_Top_Key_Chain
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Depth      : Depth_Range)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Pos <= Input'Length
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Stack_Valid
                                          (Input, Tape, Tape_Len, Pos,
                                           Open_Stack, Key_Stack, GStack, Depth, True),
     Post                   => Valid_Key_Links (Input, Tape, Tape_Len)
                               and then
                                 (Key_Stack (Depth).Last_Key_Idx = No_Link
                                  or else
                                    (Key_Stack (Depth).Last_Key_Idx < Tape_Len
                                     and then
                                       Tape (Key_Stack (Depth).Last_Key_Idx).Kind = Tok_Key))
                               and then Bloom_Covers_Chain
                                          (Input, Tape, Tape_Len,
                                           Key_Stack (Depth).Last_Key_Idx,
                                           Key_Stack (Depth).Key_Bloom);

   procedure Lemma_Wrap_Key_Not_In_Top
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Key_Stack : Key_Stack_Array;
      Depth     : Depth_Range;
      Start_P   : Byte_Count;
      Len       : Byte_Count)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len)
                               and then
                                 (Key_Stack (Depth).Last_Key_Idx = No_Link
                                  or else
                                    (Key_Stack (Depth).Last_Key_Idx < Tape_Len
                                     and then
                                       Tape (Key_Stack (Depth).Last_Key_Idx).Kind = Tok_Key))
                               and then Key_Not_In_Chain
                                          (Input, Tape, Tape_Len,
                                           Key_Stack (Depth).Last_Key_Idx, Start_P, Len),
     Post                   => Key_Not_In_Top
                                 (Input, Tape, Tape_Len, Key_Stack, Depth, Start_P, Len);

   procedure Lemma_Extract_Top_Open_Frame
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Close_Byte : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Depth      : Depth_Range;
      Check_Dup  : Boolean)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Depth >= 1
                               and then Close_Byte < Input'Length
                               and then Stack_Valid
                                          (Input, Tape, Tape_Len, Close_Byte,
                                           Open_Stack, Key_Stack, GStack, Depth, Check_Dup),
     Post                   => Open_Stack (Depth).Start_Tape < Tape_Len
                               and then Open_Stack (Depth).Start_Byte < Close_Byte;

   procedure Lemma_Extract_Stack_Facts
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Depth      : Depth_Range;
      Check_Dup  : Boolean)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Pos <= Input'Length
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Stack_Valid
                                          (Input, Tape, Tape_Len, Pos,
                                           Open_Stack, Key_Stack, GStack, Depth, Check_Dup),
     Post                   => Valid_Key_Links (Input, Tape, Tape_Len)
                               and then
                                 (if Depth >= 1 then
                                    Open_Stack (Depth).Start_Tape < Tape_Len
                                    and then Tape (Open_Stack (Depth).Start_Tape).Kind in
                                               Tok_Array_Start | Tok_Object_Start
                                    and then Open_Stack (Depth).Start_Byte < Pos
                                    and then
                                      (Key_Stack (Depth).Last_Key_Idx = No_Link
                                       or else
                                         (Key_Stack (Depth).Last_Key_Idx < Tape_Len
                                          and then
                                            Tape (Key_Stack (Depth).Last_Key_Idx).Kind =
                                              Tok_Key)));

   function Has_Duplicate_Key
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter;
      Start_P  : Byte_Count;
      Len      : Byte_Count;
      Has_Esc  : Boolean;
      Key_H    : Unsigned_32) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len)
                               and then Key_H = Strings.Hash_Json_String (Input, Start_P, Len)
                               and then (if not Has_Esc then
                                           Strings.No_Backslash (Input, Start_P, Start_P + Len))
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key))
                               and then Bloom_Covers_Chain
                                          (Input, Tape, Tape_Len, Chain_Hd, F),
     Post                   => Has_Duplicate_Key'Result =
                                 not Key_Not_In_Chain
                                       (Input, Tape, Tape_Len, Chain_Hd, Start_P, Len);

   procedure Lemma_After_Append_Key
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Old    : Key_Stack_Array;
      Key_New    : Key_Stack_Array;
      GStack     : in out Ghost_Stack_Array;
      Depth      : Depth_Range;
      Check_Dup  : Boolean;
      E          : Tape_Entry;
      Key_H      : Unsigned_32;
      Root_First : Byte_Index)
   with
     Ghost,
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then Depth >= 1
                               and then Open_Stack (Depth).Kind = Container_Object
                               and then not GStack (Depth).Has_Key
                               and then GStack (Depth).Done_End = Old_Len
                               and then Pos <= Input'Length
                               and then Root_Span_Matches (Input, Tape_Old, Old_Len, Root_First)
                               and then Stack_Valid
                                          (Input, Tape_Old, Old_Len, Pos,
                                           Open_Stack, Key_Old, GStack, Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_Old, Old_Len, Pos,
                                           Open_Stack, Depth, Check_Dup)
                               and then E.Kind = Tok_Key
                               and then Token_In_Bounds (Input, E)
                               and then Token_Content_Valid (Input, E, Closed => True)
                               and then Token_First_Byte (E) = Pos
                               and then Token_Last_Byte (E) < Input'Length
                               and then E.Link = Key_Old (Depth).Last_Key_Idx
                               and then
                                 (if Old_Len >= 1 then
                                    Tape_Old (Old_Len - 1)'Initialized
                                    and then Token_In_Bounds (Input, Tape_Old (Old_Len - 1))
                                    and then Token_Gap_Start (Tape_Old (Old_Len - 1)) <=
                                               Token_First_Byte (E)
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_Old (Old_Len - 1), E))
                               and then
                                 (if Check_Dup then
                                    Key_H = Strings.Hash_Json_String (Input, E.Start_Pos, E.Length)
                                    and then Key_Not_In_Top
                                               (Input, Tape_Old, Old_Len,
                                                Key_Old, Depth, E.Start_Pos, E.Length))
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Tape_New (Old_Len)'Initialized
                               and then Tape_New (Old_Len) = E
                               and then
                                 (for all D in 1 .. Depth - 1 =>
                                    Key_New (D) = Key_Old (D))
                               and then Key_New (Depth).Last_Key_Idx = Old_Len
                               and then
                                 (if Check_Dup then
                                    Key_New (Depth).Key_Bloom =
                                      Bloom.Insert (Key_Old (Depth).Key_Bloom, Key_H)),
     Post                   => Root_Span_Matches (Input, Tape_New, Old_Len + 1, Root_First)
                               and then GStack (Depth).Has_Key
                               and then GStack (Depth).Cur_Key = Old_Len
                               and then GStack (Depth).Done_End = Old_Len
                               and then Stack_Valid
                                          (Input, Tape_New, Old_Len + 1, Token_Last_Byte (E) + 1,
                                           Open_Stack, Key_New, GStack, Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_New, Old_Len + 1, Token_Last_Byte (E) + 1,
                                           Open_Stack, Depth, Check_Dup);

   procedure Lemma_After_Append_Primitive
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : in out Ghost_Stack_Array;
      Depth      : Depth_Range;
      Check_Dup  : Boolean;
      E          : Tape_Entry;
      Root_First : Byte_Index)
   with
     Ghost,
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then Pos <= Input'Length
                               and then Stack_Valid
                                          (Input, Tape_Old, Old_Len, Pos,
                                           Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_Old, Old_Len, Pos,
                                           Open_Stack, Depth, Check_Dup)
                               and then
                                 (if Depth = 0 then
                                    Old_Len = 0
                                  elsif Open_Stack (Depth).Kind = Container_Array then
                                    GStack (Depth).Done_End = Old_Len
                                    and then Root_Span_Matches (Input, Tape_Old, Old_Len, Root_First)
                                  else
                                    GStack (Depth).Has_Key
                                    and then GStack (Depth).Cur_Key + 1 = Old_Len
                                    and then Root_Span_Matches (Input, Tape_Old, Old_Len, Root_First))
                               and then E.Kind in Tok_Null | Tok_False | Tok_True
                                                | Tok_Number | Tok_String
                               and then Token_In_Bounds (Input, E)
                               and then Token_Content_Valid (Input, E, Closed => True)
                               and then Token_First_Byte (E) = Pos
                               and then Token_Last_Byte (E) < Input'Length
                               and then E.Link = No_Link
                               and then
                                 (if Old_Len >= 1 then
                                    Tape_Old (Old_Len - 1)'Initialized
                                    and then Token_In_Bounds (Input, Tape_Old (Old_Len - 1))
                                    and then Token_Gap_Start (Tape_Old (Old_Len - 1)) <=
                                               Token_First_Byte (E)
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_Old (Old_Len - 1), E))
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Tape_New (Old_Len)'Initialized
                               and then Tape_New (Old_Len) = E,
     Post                   => (if Depth = 0 then
                                  Old_Len + 1 = 1
                                  and then Root_Closed (Tape_New, Old_Len + 1)
                                  and then Root_Span_Matches
                                             (Input, Tape_New, Old_Len + 1, Token_First_Byte (E))
                                  and then Root_End_Matches
                                             (Input, Tape_New, Old_Len + 1, Token_Last_Byte (E))
                                else
                                  Root_Span_Matches (Input, Tape_New, Old_Len + 1, Root_First)
                                  and then GStack (Depth).Done_End = Old_Len + 1
                                  and then not GStack (Depth).Has_Key)
                               and then Stack_Valid
                                          (Input, Tape_New, Old_Len + 1, Token_Last_Byte (E) + 1,
                                           Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_New, Old_Len + 1, Token_Last_Byte (E) + 1,
                                           Open_Stack, Depth, Check_Dup);

   procedure Lemma_After_Open_Container
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Byte_Pos   : Byte_Index;
      Open_Old   : Open_Stack_Array;
      Open_New   : Open_Stack_Array;
      Key_Old    : Key_Stack_Array;
      Key_New    : Key_Stack_Array;
      GStack     : in out Ghost_Stack_Array;
      Old_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      CKind      : Container_Kind;
      Root_First : Byte_Index)
   with
     Ghost,
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then Old_Depth < Max_Nesting_Depth
                               and then Byte_Pos < Input'Length
                               and then
                                 (if CKind = Container_Array then Input (Byte_Pos) = 16#5B#
                                  else Input (Byte_Pos) = 16#7B#)
                               and then Stack_Valid
                                          (Input, Tape_Old, Old_Len, Byte_Pos,
                                           Open_Old, Key_Old, GStack, Old_Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_Old, Old_Len, Byte_Pos,
                                           Open_Old, Old_Depth, Check_Dup)
                               and then
                                 (if Old_Depth = 0 then
                                    Old_Len = 0
                                  elsif Open_Old (Old_Depth).Kind = Container_Array then
                                    GStack (Old_Depth).Done_End = Old_Len
                                    and then Root_Span_Matches (Input, Tape_Old, Old_Len, Root_First)
                                  else
                                    GStack (Old_Depth).Has_Key
                                    and then GStack (Old_Depth).Cur_Key + 1 = Old_Len
                                    and then Root_Span_Matches (Input, Tape_Old, Old_Len, Root_First))
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Tape_New (Old_Len)'Initialized
                               and then Tape_New (Old_Len) =
                                 (Kind      => (if CKind = Container_Array then Tok_Array_Start
                                                else Tok_Object_Start),
                                  Flags     => Flag_None,
                                  Reserved  => 0,
                                  Start_Pos => Byte_Pos,
                                  Length    => 1,
                                  Link      => No_Link)
                               and then
                                 (if Old_Len >= 1 then
                                    Tape_Old (Old_Len - 1)'Initialized
                                    and then Token_In_Bounds (Input, Tape_Old (Old_Len - 1))
                                    and then Token_Gap_Start (Tape_Old (Old_Len - 1)) <= Byte_Pos
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_Old (Old_Len - 1),
                                                Tape_New (Old_Len)))
                               and then
                                 (for all D in 1 .. Old_Depth =>
                                    Open_New (D) = Open_Old (D)
                                    and then Key_New (D) = Key_Old (D))
                               and then Open_New (Old_Depth + 1) =
                                 (Kind       => CKind,
                                  Start_Tape => Old_Len,
                                  Start_Byte => Byte_Pos)
                               and then Key_New (Old_Depth + 1) =
                                 (Last_Key_Idx => No_Link,
                                  Key_Bloom    => Bloom.Empty),
     Post                   => (if Old_Depth = 0 then
                                  Root_Span_Matches (Input, Tape_New, Old_Len + 1, Byte_Pos)
                                else
                                  Root_Span_Matches (Input, Tape_New, Old_Len + 1, Root_First))
                               and then GStack (Old_Depth + 1).Done_End = Old_Len + 1
                               and then not GStack (Old_Depth + 1).Has_Key
                               and then Stack_Valid
                                          (Input, Tape_New, Old_Len + 1, Byte_Pos + 1,
                                           Open_New, Key_New, GStack, Old_Depth + 1, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_New, Old_Len + 1, Byte_Pos + 1,
                                           Open_New, Old_Depth + 1, Check_Dup);

   procedure Lemma_After_Close_Container
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Close_Byte : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : in out Ghost_Stack_Array;
      Old_Depth  : Depth_Range;
      Check_Dup  : Boolean;
      Root_First : Byte_Index)
   with
     Ghost,
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length = Tape_Old'Length
                               and then Old_Len < Tape_Old'Length
                               and then Old_Depth >= 1
                               and then Close_Byte < Input'Length
                               and then not GStack (Old_Depth).Has_Key
                               and then GStack (Old_Depth).Done_End = Old_Len
                               and then Root_Span_Matches (Input, Tape_Old, Old_Len, Root_First)
                               and then
                                 (if Open_Stack (Old_Depth).Kind = Container_Array then
                                    Input (Close_Byte) = 16#5D#
                                  else
                                    Input (Close_Byte) = 16#7D#)
                               and then Stack_Valid
                                          (Input, Tape_Old, Old_Len, Close_Byte,
                                           Open_Stack, Key_Stack, GStack, Old_Depth, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_Old, Old_Len, Close_Byte,
                                           Open_Stack, Old_Depth, Check_Dup)
                               and then Open_Stack (Old_Depth).Start_Tape < Old_Len
                               and then Open_Stack (Old_Depth).Start_Byte < Close_Byte
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    Tape_New (K)'Initialized
                                    and then
                                      (if K /= Open_Stack (Old_Depth).Start_Tape then
                                         Tape_New (K) = Tape_Old (K)))
                               and then
                                 Tape_New (Open_Stack (Old_Depth).Start_Tape) =
                                   (Tape_Old (Open_Stack (Old_Depth).Start_Tape) with delta
                                      Length => (Close_Byte - Open_Stack (Old_Depth).Start_Byte) + 1,
                                      Link   => Old_Len)
                               and then Tape_New (Old_Len)'Initialized
                               and then Tape_New (Old_Len) =
                                 (Kind      => (if Open_Stack (Old_Depth).Kind = Container_Array then
                                                  Tok_Array_End
                                                else
                                                  Tok_Object_End),
                                  Flags     => Flag_None,
                                  Reserved  => 0,
                                  Start_Pos => Close_Byte,
                                  Length    => 1,
                                  Link      => Open_Stack (Old_Depth).Start_Tape)
                               and then Tape_Old (Old_Len - 1)'Initialized
                               and then Token_In_Bounds (Input, Tape_Old (Old_Len - 1))
                               and then Token_Gap_Start (Tape_Old (Old_Len - 1)) <= Close_Byte
                               and then Valid_Inter_Token_Gap
                                          (Input, Tape_Old (Old_Len - 1), Tape_New (Old_Len)),
     Post                   => Root_Span_Matches (Input, Tape_New, Old_Len + 1, Root_First)
                               and then
                                 (if Old_Depth - 1 = 0 then
                                    Root_Closed (Tape_New, Old_Len + 1)
                                    and then Root_End_Matches
                                               (Input, Tape_New, Old_Len + 1, Close_Byte)
                                  else
                                    GStack (Old_Depth - 1).Done_End = Old_Len + 1
                                    and then not GStack (Old_Depth - 1).Has_Key)
                               and then Stack_Valid
                                          (Input, Tape_New, Old_Len + 1, Close_Byte + 1,
                                           Open_Stack, Key_Stack, GStack, Old_Depth - 1, Check_Dup)
                               and then Partial_Tape_Valid
                                          (Input, Tape_New, Old_Len + 1, Close_Byte + 1,
                                           Open_Stack, Old_Depth - 1, Check_Dup);

   procedure Lemma_Finalize_Closed_Tape
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Parsed_End : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Check_Dup  : Boolean;
      Root_First : Byte_Index;
      Root_Last  : Byte_Index)
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len >= 1
                               and then Tape_Len <= Tape'Length
                               and then Parsed_End <= Input'Length
                               and then Root_Last + 1 = Parsed_End
                               and then Root_Closed (Tape, Tape_Len)
                               and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
                               and then Root_End_Matches (Input, Tape, Tape_Len, Root_Last)
                               and then All_Whitespace (Input, 0, Root_First)
                               and then All_Whitespace (Input, Parsed_End, Input'Length)
                               and then Partial_Tape_Valid
                                          (Input, Tape, Tape_Len, Parsed_End,
                                           Open_Stack, 0, Check_Dup),
     Post                   => Valid_Closed_Tape
                                 (Input, Tape, Tape_Len, Parsed_End, Check_Dup);

end Spark_Json.Parser_State;
