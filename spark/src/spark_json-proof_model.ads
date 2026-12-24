pragma SPARK_Mode (On);

with Spark_Json.Bloom;
with Spark_Json.Numbers;
with Spark_Json.Strings;

--  Formal Ghost specification model and inductive proof lemmas for the JSON
--  tape AST, LIFO nesting, non-overlapping spans, inter-token RFC 8259
--  separators, complete key-chain uniqueness, and zero-false-negative Bloom
--  filtering.
--
--  Recursive predicate bodies are completed in the package body so
--  Spark_Json.Parser reasons algebraically via proved lemmas without
--  triggering SMT E-matching recursion loops inside universal quantifiers.
package Spark_Json.Proof_Model
  with Pure, No_Elaboration_Code_All, Ghost
is
   function Tape_Initialized
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (for all I in 0 .. Tape_Len - 1 => Tape (I)'Initialized)
   with
     Relaxed_Initialization => Tape,
     Pre => Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Token_Content_Valid
     (Input  : Byte_Array;
      E      : Tape_Entry;
      Closed : Boolean) return Boolean
   is
     (E.Reserved = 0
      and then
        (case E.Kind is
           when Tok_Null =>
             E.Flags = Flag_None
             and then E.Link = No_Link
             and then E.Length = 4
             and then Is_Null_Bytes (Input, E.Start_Pos),
           when Tok_True =>
             E.Flags = Flag_None
             and then E.Link = No_Link
             and then E.Length = 4
             and then Is_True_Bytes (Input, E.Start_Pos),
           when Tok_False =>
             E.Flags = Flag_None
             and then E.Link = No_Link
             and then E.Length = 5
             and then Is_False_Bytes (Input, E.Start_Pos),
           when Tok_Number =>
             E.Link = No_Link
             and then Numbers.Is_Valid_Json_Number (Input, E.Start_Pos, E.Length)
             and then Numbers.Number_Flags_Valid (Input, E.Start_Pos, E.Length, E.Flags),
           when Tok_String =>
             E.Link = No_Link
             and then E.Flags in Flag_None | Flag_Has_Escape
             and then Input (E.Start_Pos - 1) = 16#22#
             and then Input (E.Start_Pos + E.Length) = 16#22#
             and then Strings.Is_Valid_Json_String (Input, E.Start_Pos, E.Length)
             and then
               (if not Has_Escape_Flag (E.Flags) then
                  Strings.No_Backslash (Input, E.Start_Pos, E.Start_Pos + E.Length)),
           when Tok_Key =>
             E.Flags in Flag_None | Flag_Has_Escape
             and then Input (E.Start_Pos - 1) = 16#22#
             and then Input (E.Start_Pos + E.Length) = 16#22#
             and then Strings.Is_Valid_Json_String (Input, E.Start_Pos, E.Length)
             and then
               (if not Has_Escape_Flag (E.Flags) then
                  Strings.No_Backslash (Input, E.Start_Pos, E.Start_Pos + E.Length)),
           when Tok_Array_Start =>
             E.Flags = Flag_None
             and then E.Length >= 1
             and then Input (E.Start_Pos) = 16#5B#
             and then
               (if Closed then
                  E.Length >= 2
                  and then Input ((E.Start_Pos + E.Length) - 1) = 16#5D#),
           when Tok_Array_End =>
             E.Flags = Flag_None
             and then E.Length = 1
             and then Input (E.Start_Pos) = 16#5D#,
           when Tok_Object_Start =>
             E.Flags = Flag_None
             and then E.Length >= 1
             and then Input (E.Start_Pos) = 16#7B#
             and then
               (if Closed then
                  E.Length >= 2
                  and then Input ((E.Start_Pos + E.Length) - 1) = 16#7D#),
           when Tok_Object_End =>
             E.Flags = Flag_None
             and then E.Length = 1
             and then Input (E.Start_Pos) = 16#7D#))
   with
     Pre => Valid_Input (Input) and then Token_In_Bounds (Input, E);

   --  True iff Input(From .. To_Excl - 1) consists of optional JSON whitespace,
   --  a single separator byte `Sep` (',' or ':'), and optional JSON whitespace.
   --  Completed in the package body so nested existentials do not leak to callers.
   function Has_Single_Sep
     (Input   : Byte_Array;
      From    : Byte_Count;
      To_Excl : Byte_Count;
      Sep     : Byte) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then From <= To_Excl
               and then To_Excl <= Input'Length;

   --  Exact RFC 8259 byte-gap rule between any two consecutive tape entries:
   --    * After `[` or `{`: whitespace only (covers both empty and non-empty containers).
   --    * After an object key: optional whitespace, single `:`, optional whitespace.
   --    * Before `]` or `}` (after a value): whitespace only (forbids trailing commas).
   --    * Between sibling values / key-value pairs: optional whitespace, single `,`,
   --      optional whitespace (forbids omitted commas and skipped interior bytes).
   --  Completed in the package body so nested existential/universal quantifiers
   --  do not leak into callers' universal tape invariants.
   function Valid_Inter_Token_Gap
     (Input : Byte_Array;
      Prev  : Tape_Entry;
      Curr  : Tape_Entry) return Boolean
   with
     Global => null,
     Pre    => Valid_Input (Input)
               and then Token_In_Bounds (Input, Prev)
               and then Token_In_Bounds (Input, Curr)
               and then Token_Gap_Start (Prev) <= Token_First_Byte (Curr);

   procedure Lemma_Inter_Token_Gap_Ws
     (Input : Byte_Array;
      Prev  : Tape_Entry;
      Curr  : Tape_Entry)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Token_In_Bounds (Input, Prev)
               and then Token_In_Bounds (Input, Curr)
               and then Token_Gap_Start (Prev) <= Token_First_Byte (Curr)
               and then
                 (Prev.Kind in Tok_Array_Start | Tok_Object_Start
                  or else
                    (Prev.Kind /= Tok_Key
                     and then Curr.Kind in Tok_Array_End | Tok_Object_End))
               and then All_Whitespace
                          (Input, Token_Gap_Start (Prev), Token_First_Byte (Curr)),
     Post   => Valid_Inter_Token_Gap (Input, Prev, Curr);

   procedure Lemma_Inter_Token_Gap_Sep
     (Input   : Byte_Array;
      Prev    : Tape_Entry;
      Curr    : Tape_Entry;
      Sep_Pos : Byte_Index;
      Sep     : Byte)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Token_In_Bounds (Input, Prev)
               and then Token_In_Bounds (Input, Curr)
               and then Token_Gap_Start (Prev) <= Sep_Pos
               and then Sep_Pos < Token_First_Byte (Curr)
               and then Input (Sep_Pos) = Sep
               and then All_Whitespace (Input, Token_Gap_Start (Prev), Sep_Pos)
               and then All_Whitespace (Input, Sep_Pos + 1, Token_First_Byte (Curr))
               and then
                 ((Prev.Kind = Tok_Key and then Sep = 16#3A#)
                  or else
                  (Prev.Kind not in Tok_Array_Start | Tok_Object_Start | Tok_Key
                   and then Curr.Kind not in Tok_Array_End | Tok_Object_End
                   and then Sep = 16#2C#)),
     Post   => Valid_Inter_Token_Gap (Input, Prev, Curr);

   procedure Lemma_Inter_Token_Gap_Same_Spans
     (Input : Byte_Array;
      Prev1 : Tape_Entry;
      Curr1 : Tape_Entry;
      Prev2 : Tape_Entry;
      Curr2 : Tape_Entry)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Token_In_Bounds (Input, Prev1)
               and then Token_In_Bounds (Input, Curr1)
               and then Token_In_Bounds (Input, Prev2)
               and then Token_In_Bounds (Input, Curr2)
               and then Token_Gap_Start (Prev1) <= Token_First_Byte (Curr1)
               and then Prev2.Kind = Prev1.Kind
               and then Token_Gap_Start (Prev2) = Token_Gap_Start (Prev1)
               and then Curr2.Kind = Curr1.Kind
               and then Token_First_Byte (Curr2) = Token_First_Byte (Curr1)
               and then Valid_Inter_Token_Gap (Input, Prev1, Curr1),
     Post   => Valid_Inter_Token_Gap (Input, Prev2, Curr2);

   procedure Lemma_Preserve_Inter_Token_Gaps
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count)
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
                               and then Tape_Initialized (Tape_Old, Old_Len)
                               and then Tape_Initialized (Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    Token_In_Bounds (Input, Tape_Old (K))
                                    and then Token_In_Bounds (Input, Tape_New (K))
                                    and then Tape_New (K).Kind = Tape_Old (K).Kind
                                    and then Token_First_Byte (Tape_New (K)) =
                                               Token_First_Byte (Tape_Old (K))
                                    and then Token_Gap_Start (Tape_New (K)) =
                                               Token_Gap_Start (Tape_Old (K)))
                               and then
                                 (for all I in 0 .. Old_Len - 2 =>
                                    Token_First_Byte (Tape_Old (I)) <
                                      Token_First_Byte (Tape_Old (I + 1))
                                    and then Token_Gap_Start (Tape_Old (I)) <=
                                      Token_First_Byte (Tape_Old (I + 1))
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_Old (I), Tape_Old (I + 1))),
     Post                   =>
       (for all I in 0 .. Old_Len - 2 =>
          Token_First_Byte (Tape_New (I)) < Token_First_Byte (Tape_New (I + 1))
          and then Token_Gap_Start (Tape_New (I)) <= Token_First_Byte (Tape_New (I + 1))
          and then Valid_Inter_Token_Gap (Input, Tape_New (I), Tape_New (I + 1)));

   function Valid_Inter_Token_Bytes
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (Tape_Initialized (Tape, Tape_Len)
      and then
        (for all I in 0 .. Tape_Len - 1 => Token_In_Bounds (Input, Tape (I)))
      and then
        (for all I in 0 .. Tape_Len - 2 =>
           Token_Gap_Start (Tape (I)) <= Token_First_Byte (Tape (I + 1))
           and then Valid_Inter_Token_Gap (Input, Tape (I), Tape (I + 1))))
   with
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Valid_Key_Links
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (Tape_Initialized (Tape, Tape_Len)
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           Token_In_Bounds (Input, Tape (I))
           and then
             (if Tape (I).Kind = Tok_Key then
                Strings.Is_Valid_Json_String
                  (Input, Tape (I).Start_Pos, Tape (I).Length)
                and then
                  (if not Has_Escape_Flag (Tape (I).Flags) then
                     Strings.No_Backslash
                       (Input,
                        Tape (I).Start_Pos,
                        Tape (I).Start_Pos + Tape (I).Length))
                and then
                  (Tape (I).Link = No_Link
                   or else
                     (Tape (I).Link < I
                      and then Tape (Tape (I).Link).Kind = Tok_Key)))))
   with
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Next_Node
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Idx      : Tape_Index) return Tape_Count
   is
     (if Tape (Idx).Kind in Tok_Array_Start | Tok_Object_Start then
        Tape (Idx).Link + 1
      else
        Idx + 1)
   with
     Relaxed_Initialization => Tape,
     Pre  => Tape'First = 0
             and then Tape'Length <= Max_Tape_Size
             and then Tape_Len <= Tape'Length
             and then Idx < Tape_Len
             and then Tape (Idx)'Initialized
             and then
               (if Tape (Idx).Kind in Tok_Array_Start | Tok_Object_Start then
                  Tape (Idx).Link /= No_Link
                  and then Tape (Idx).Link > Idx
                  and then Tape (Idx).Link < Tape_Len),
     Post => Next_Node'Result > Idx and then Next_Node'Result <= Tape_Len;

   --  Abstract recursive predicates (completed in private part)

   function Key_Not_In_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count) return Boolean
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
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len)
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key));

   function In_Key_Chain
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      Target   : Tape_Index) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Subprogram_Variant     =>
       (Decreases => (if Chain_Hd = No_Link then 0 else Chain_Hd + 1)),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Tape_Initialized (Tape, Tape_Len)
                               and then
                                 (for all I in 0 .. Tape_Len - 1 =>
                                    (if Tape (I).Kind = Tok_Key then
                                       Tape (I).Link = No_Link
                                       or else
                                         (Tape (I).Link < I
                                          and then Tape (Tape (I).Link).Kind = Tok_Key)))
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key));

   function Bloom_Covers_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter) return Boolean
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
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key));

   function Valid_Array_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop <= Tape_Len;

   function Valid_Object_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop <= Tape_Len;

   function Valid_Object_Prefix
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop <= Tape_Len;

   function Is_Direct_Key_Of_Object
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      Target   : Tape_Index) return Boolean
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop <= Tape_Len
                               and then Valid_Object_Structure
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key);

   function All_Keys_Unique_In_Objects
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (for all I in 0 .. Tape_Len - 1 =>
        (if Tape (I).Kind = Tok_Key then
           Key_Not_In_Chain
             (Input, Tape, Tape_Len,
              Tape (I).Link,
              Tape (I).Start_Pos,
              Tape (I).Length)))
   with
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length
            and then Valid_Key_Links (Input, Tape, Tape_Len);

   --  Base-case & step lemmas so callers never need to unfold recursive bodies

   procedure Lemma_Empty_Structures
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Pos_Idx  : Tape_Count;
      F        : Bloom.Filter)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Pos_Idx <= Tape_Len
                               and then Valid_Key_Links (Input, Tape, Tape_Len),
     Post                   => Valid_Array_Structure (Tape, Tape_Len, Pos_Idx, Pos_Idx)
                               and then Valid_Object_Prefix
                                          (Tape, Tape_Len, Pos_Idx, Pos_Idx, No_Link, No_Link)
                               and then Bloom_Covers_Chain
                                          (Input, Tape, Tape_Len, No_Link, F);

   procedure Lemma_Key_Not_In_Empty_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len),
     Post                   => Key_Not_In_Chain
                                 (Input, Tape, Tape_Len, No_Link, Start_P, Len);

   procedure Lemma_Key_Chain_Step
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      K        : Tape_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then K < Tape_Len
                               and then Tape (K).Kind = Tok_Key
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len),
     Post                   => Key_Not_In_Chain (Input, Tape, Tape_Len, K, Start_P, Len) =
                                 (not Strings.Strings_Decode_Equal
                                        (Input, Tape (K).Start_Pos, Tape (K).Length,
                                         Start_P, Len)
                                  and then Key_Not_In_Chain
                                             (Input, Tape, Tape_Len,
                                              Tape (K).Link, Start_P, Len));

   procedure Lemma_Bloom_Miss_Not_In_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter;
      Start_P  : Byte_Count;
      Len      : Byte_Count;
      Key_H    : Unsigned_32)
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
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len)
                               and then Key_H = Strings.Hash_Json_String (Input, Start_P, Len)
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key))
                               and then Bloom_Covers_Chain
                                          (Input, Tape, Tape_Len, Chain_Hd, F)
                               and then not Bloom.May_Contain (F, Key_H),
     Post                   => Key_Not_In_Chain
                                 (Input, Tape, Tape_Len, Chain_Hd, Start_P, Len);

   procedure Lemma_Bloom_Insert_Covers
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      New_Key  : Tape_Index;
      F_Old    : Bloom.Filter;
      Key_H    : Unsigned_32)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then New_Key < Tape_Len
                               and then Tape (New_Key).Kind = Tok_Key
                               and then Key_H = Strings.Hash_Json_String
                                                  (Input, Tape (New_Key).Start_Pos,
                                                   Tape (New_Key).Length)
                               and then Bloom_Covers_Chain
                                          (Input, Tape, Tape_Len,
                                           Tape (New_Key).Link, F_Old),
     Post                   => Bloom_Covers_Chain
                                 (Input, Tape, Tape_Len,
                                  New_Key, Bloom.Insert (F_Old, Key_H));

   procedure Lemma_Bloom_Frame
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter)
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
                                 (for all J in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (J).Kind = Tok_Key then
                                       Tape_New (J) = Tape_Old (J)))
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Old_Len
                                     and then Tape_Old (Chain_Hd).Kind = Tok_Key))
                               and then Bloom_Covers_Chain
                                          (Input, Tape_Old, Old_Len, Chain_Hd, F),
     Post                   => Bloom_Covers_Chain
                                 (Input, Tape_New, New_Len, Chain_Hd, F);

   procedure Lemma_Key_Chain_Frame
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Chain_Hd : Link_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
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
                                 (for all J in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (J).Kind = Tok_Key then
                                       Tape_New (J) = Tape_Old (J)))
                               and then Start_P <= Input'Length
                               and then Len <= Input'Length - Start_P
                               and then Strings.Is_Valid_Json_String (Input, Start_P, Len)
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Old_Len
                                     and then Tape_Old (Chain_Hd).Kind = Tok_Key))
                               and then Key_Not_In_Chain
                                          (Input, Tape_Old, Old_Len, Chain_Hd, Start_P, Len),
     Post                   => Key_Not_In_Chain
                                 (Input, Tape_New, New_Len, Chain_Hd, Start_P, Len);

   procedure Lemma_All_Keys_Frame
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count)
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
                                 (for all J in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (J).Kind = Tok_Key then
                                       Tape_New (J) = Tape_Old (J)))
                               and then All_Keys_Unique_In_Objects
                                          (Input, Tape_Old, Old_Len),
     Post                   =>
       (for all I in 0 .. Old_Len - 1 =>
          (if Tape_New (I).Kind = Tok_Key and then Tape_Old (I).Kind = Tok_Key then
             Key_Not_In_Chain
               (Input, Tape_New, New_Len,
                Tape_New (I).Link,
                Tape_New (I).Start_Pos,
                Tape_New (I).Length)));

   procedure Lemma_Array_Structure_Frame
     (Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count)
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Cur <= Stop
                               and then Stop <= Old_Len
                               and then Stop <= New_Len
                               and then
                                 (for all K in Cur .. Stop - 1 =>
                                    Tape_Old (K)'Initialized
                                    and then Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Valid_Array_Structure (Tape_Old, Old_Len, Cur, Stop),
     Post                   => Valid_Array_Structure (Tape_New, New_Len, Cur, Stop);

   procedure Lemma_Object_Structure_Frame
     (Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index)
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Cur <= Stop
                               and then Stop <= Old_Len
                               and then Stop <= New_Len
                               and then
                                 (for all K in Cur .. Stop - 1 =>
                                    Tape_Old (K)'Initialized
                                    and then Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Valid_Object_Structure
                                          (Tape_Old, Old_Len, Cur, Stop, Prev_Key),
     Post                   => Valid_Object_Structure
                                 (Tape_New, New_Len, Cur, Stop, Prev_Key);

   procedure Lemma_Object_Prefix_Frame
     (Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index)
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Cur <= Stop
                               and then Stop <= Old_Len
                               and then Stop <= New_Len
                               and then
                                 (for all K in Cur .. Stop - 1 =>
                                    Tape_Old (K)'Initialized
                                    and then Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Valid_Object_Prefix
                                          (Tape_Old, Old_Len, Cur, Stop, Prev_Key, End_Key),
     Post                   => Valid_Object_Prefix
                                 (Tape_New, New_Len, Cur, Stop, Prev_Key, End_Key);

   procedure Lemma_Prefix_To_Object_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop <= Tape_Len
                               and then Valid_Object_Prefix
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key, End_Key),
     Post                   => Valid_Object_Structure (Tape, Tape_Len, Cur, Stop, Prev_Key);

   procedure Lemma_Extend_Array_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      New_Stop : Tape_Count)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop < New_Stop
                               and then New_Stop <= Tape_Len
                               and then Valid_Array_Structure (Tape, Tape_Len, Cur, Stop)
                               and then Tape (Stop)'Initialized
                               and then Is_Value_Start (Tape (Stop).Kind)
                               and then
                                 (if Tape (Stop).Kind in Tok_Array_Start | Tok_Object_Start then
                                    Tape (Stop).Link /= No_Link
                                    and then Tape (Stop).Link > Stop
                                    and then Tape (Stop).Link < New_Stop)
                               and then Next_Node (Tape, Tape_Len, Stop) = New_Stop,
     Post                   => Valid_Array_Structure (Tape, Tape_Len, Cur, New_Stop);

   procedure Lemma_Extend_Object_Prefix
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      New_Stop : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Cur <= Stop
                               and then Stop + 1 < New_Stop
                               and then New_Stop <= Tape_Len
                               and then Valid_Object_Prefix
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key, End_Key)
                               and then Tape (Stop)'Initialized
                               and then Tape (Stop + 1)'Initialized
                               and then Tape (Stop).Kind = Tok_Key
                               and then Tape (Stop).Link = End_Key
                               and then Is_Value_Start (Tape (Stop + 1).Kind)
                               and then
                                 (if Tape (Stop + 1).Kind in Tok_Array_Start | Tok_Object_Start
                                  then
                                    Tape (Stop + 1).Link /= No_Link
                                    and then Tape (Stop + 1).Link > Stop + 1
                                    and then Tape (Stop + 1).Link < New_Stop)
                               and then Next_Node (Tape, Tape_Len, Stop + 1) = New_Stop,
     Post                   => Valid_Object_Prefix
                                 (Tape, Tape_Len, Cur, New_Stop, Prev_Key, Stop);

   procedure Lemma_Preserve_Closed_Structures
     (Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Ignore_Idx : Link_Index)
   with
     Relaxed_Initialization => (Tape_Old, Tape_New),
     Global                 => null,
     Always_Terminates,
     Pre                    => Tape_Old'First = 0
                               and then Tape_Old'Length <= Max_Tape_Size
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len <= Tape_Old'Length
                               and then New_Len <= Tape_New'Length
                               and then Old_Len <= New_Len
                               and then Tape_Initialized (Tape_Old, Old_Len)
                               and then Tape_Initialized (Tape_New, New_Len)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if K /= Ignore_Idx then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all I in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (I).Kind = Tok_Array_Start
                                       and then Tape_Old (I).Link /= No_Link
                                     then
                                       I /= Ignore_Idx
                                       and then Tape_Old (I).Link > I
                                       and then Tape_Old (I).Link < Old_Len
                                       and then not (Ignore_Idx in I + 1 .. Tape_Old (I).Link - 1)
                                       and then Valid_Array_Structure
                                                  (Tape_Old, Old_Len, I + 1, Tape_Old (I).Link)
                                     elsif Tape_Old (I).Kind = Tok_Object_Start
                                       and then Tape_Old (I).Link /= No_Link
                                     then
                                       I /= Ignore_Idx
                                       and then Tape_Old (I).Link > I
                                       and then Tape_Old (I).Link < Old_Len
                                       and then not (Ignore_Idx in I + 1 .. Tape_Old (I).Link - 1)
                                       and then Valid_Object_Structure
                                                  (Tape_Old, Old_Len,
                                                   I + 1, Tape_Old (I).Link, No_Link))),
     Post                   =>
       (for all I in 0 .. Old_Len - 1 =>
          (if I /= Ignore_Idx and then Tape_Old (I).Kind = Tok_Array_Start
             and then Tape_Old (I).Link /= No_Link
           then
             Valid_Array_Structure (Tape_New, New_Len, I + 1, Tape_New (I).Link)
           elsif I /= Ignore_Idx and then Tape_Old (I).Kind = Tok_Object_Start
             and then Tape_Old (I).Link /= No_Link
           then
             Valid_Object_Structure (Tape_New, New_Len, I + 1, Tape_New (I).Link, No_Link)));

   --  Corollary theorem: Valid_Object_Structure + All_Keys_Unique_In_Objects
   --  mathematically guarantees COMPLETE pairwise distinctness of ALL direct keys
   --  K1 < K2 of any object under decoded Unicode scalar equality (zero skipped keys).
   procedure Lemma_Object_Direct_Keys_Pairwise_Distinct
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      K1, K2   : Tape_Index)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
     Pre                    => Valid_Input (Input)
                               and then Tape'First = 0
                               and then Tape'Length <= Max_Tape_Size
                               and then Tape_Len <= Tape'Length
                               and then Valid_Key_Links (Input, Tape, Tape_Len)
                               and then All_Keys_Unique_In_Objects (Input, Tape, Tape_Len)
                               and then Cur <= Stop
                               and then Stop <= Tape_Len
                               and then
                                 (Prev_Key = No_Link
                                  or else
                                    (Prev_Key < Cur
                                     and then Tape (Prev_Key).Kind = Tok_Key))
                               and then Valid_Object_Structure
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key)
                               and then K1 < K2
                               and then Is_Direct_Key_Of_Object
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key, K1)
                               and then Is_Direct_Key_Of_Object
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key, K2),
     Post                   => K1 < Stop
                               and then K2 < Stop
                               and then Tape (K1).Kind = Tok_Key
                               and then Tape (K2).Kind = Tok_Key
                               and then not Strings.Strings_Decode_Equal
                                              (Input,
                                               Tape (K1).Start_Pos, Tape (K1).Length,
                                               Tape (K2).Start_Pos, Tape (K2).Length);

   --  Bijective, LIFO-properly-nested container links (zero crossing brackets).
   function Valid_Closed_Container_Links
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (Tape_Initialized (Tape, Tape_Len)
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           (case Tape (I).Kind is
              when Tok_Array_Start =>
                Tape (I).Link /= No_Link
                and then Tape (I).Link > I
                and then Tape (I).Link < Tape_Len
                and then Tape (Tape (I).Link).Kind = Tok_Array_End
                and then Tape (Tape (I).Link).Link = I
                and then
                  (for all J in I + 1 .. Tape (I).Link - 1 =>
                     (if Tape (J).Kind in Tok_Array_Start | Tok_Array_End
                                        | Tok_Object_Start | Tok_Object_End
                      then
                        Tape (J).Link > I and then Tape (J).Link < Tape (I).Link)),
              when Tok_Array_End =>
                Tape (I).Link /= No_Link
                and then Tape (I).Link < I
                and then Tape (Tape (I).Link).Kind = Tok_Array_Start
                and then Tape (Tape (I).Link).Link = I,
              when Tok_Object_Start =>
                Tape (I).Link /= No_Link
                and then Tape (I).Link > I
                and then Tape (I).Link < Tape_Len
                and then Tape (Tape (I).Link).Kind = Tok_Object_End
                and then Tape (Tape (I).Link).Link = I
                and then
                  (for all J in I + 1 .. Tape (I).Link - 1 =>
                     (if Tape (J).Kind in Tok_Array_Start | Tok_Array_End
                                        | Tok_Object_Start | Tok_Object_End
                      then
                        Tape (J).Link > I and then Tape (J).Link < Tape (I).Link)),
              when Tok_Object_End =>
                Tape (I).Link /= No_Link
                and then Tape (I).Link < I
                and then Tape (Tape (I).Link).Kind = Tok_Object_Start
                and then Tape (Tape (I).Link).Link = I,
              when others =>
                True)))
   with
     Relaxed_Initialization => Tape,
     Pre => Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   --  Non-overlapping monotonic token offsets + strict byte containment inside every container.
   function Monotonic_And_Contained
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Parsed_End : Byte_Count) return Boolean
   is
     (Tape_Initialized (Tape, Tape_Len)
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           Token_In_Bounds (Input, Tape (I))
           and then Token_Last_Byte (Tape (I)) < Parsed_End)
      and then
        (for all I in 0 .. Tape_Len - 2 =>
           Token_First_Byte (Tape (I)) < Token_First_Byte (Tape (I + 1))
           and then Token_Gap_Start (Tape (I)) <= Token_First_Byte (Tape (I + 1)))
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           (if Tape (I).Kind in Tok_Array_Start | Tok_Object_Start
              and then Tape (I).Link /= No_Link
              and then Tape (I).Link < Tape_Len
            then
              Token_Last_Byte (Tape (I)) = Tape (Tape (I).Link).Start_Pos
              and then
                (for all J in I + 1 .. Tape (I).Link - 1 =>
                   Token_First_Byte (Tape (J)) > Tape (I).Start_Pos
                   and then Token_Last_Byte (Tape (J)) < Tape (Tape (I).Link).Start_Pos))))
   with
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Parsed_End <= Input'Length
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   --  Complete closed-tape acceptance soundness postcondition:
   --  together with leading/trailing All_Whitespace and Token_Content_Valid,
   --  Valid_Inter_Token_Bytes partitions 100% of Input(0 .. Input'Length - 1)
   --  into exact non-overlapping RFC 8259 tokens, whitespace, `:`, and `,`.
   function Valid_Closed_Tape
     (Input             : Byte_Array;
      Tape              : Tape_Array;
      Tape_Len          : Tape_Count;
      Parsed_End        : Byte_Count;
      Check_Unique_Keys : Boolean) return Boolean
   is
     (Tape_Len >= 1
      and then Parsed_End >= 1
      and then Valid_Key_Links (Input, Tape, Tape_Len)
      and then Valid_Closed_Container_Links (Tape, Tape_Len)
      and then Monotonic_And_Contained (Input, Tape, Tape_Len, Parsed_End)
      and then Valid_Inter_Token_Bytes (Input, Tape, Tape_Len)
      and then All_Whitespace (Input, 0, Token_First_Byte (Tape (0)))
      and then Token_Last_Byte (Tape (0)) + 1 = Parsed_End
      and then Token_Last_Byte (Tape (Tape_Len - 1)) + 1 = Parsed_End
      and then All_Whitespace (Input, Parsed_End, Input'Length)
      and then Is_Value_Start (Tape (0).Kind)
      and then Next_Node (Tape, Tape_Len, 0) = Tape_Len
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           Token_Content_Valid (Input, Tape (I), Closed => True)
           and then
             (if Tape (I).Kind = Tok_Array_Start then
                Valid_Array_Structure (Tape, Tape_Len, I + 1, Tape (I).Link)
              elsif Tape (I).Kind = Tok_Object_Start then
                Valid_Object_Structure
                  (Tape, Tape_Len, I + 1, Tape (I).Link, No_Link)))
      and then
        (if Check_Unique_Keys then
           All_Keys_Unique_In_Objects (Input, Tape, Tape_Len)))
   with
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Parsed_End <= Input'Length
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

end Spark_Json.Proof_Model;
