pragma SPARK_Mode (On);

package body Spark_Json.Proof_Model is

   function Has_Single_Sep
     (Input   : Byte_Array;
      From    : Byte_Count;
      To_Excl : Byte_Count;
      Sep     : Byte) return Boolean
   is
     (for some C in From .. To_Excl - 1 =>
        Input (C) = Sep
        and then All_Whitespace (Input, From, C)
        and then All_Whitespace (Input, C + 1, To_Excl));

   function Valid_Inter_Token_Gap
     (Input : Byte_Array;
      Prev  : Tape_Entry;
      Curr  : Tape_Entry) return Boolean
   is
     (if Prev.Kind in Tok_Array_Start | Tok_Object_Start then
        All_Whitespace (Input, Token_Gap_Start (Prev), Token_First_Byte (Curr))
      elsif Prev.Kind = Tok_Key then
        Has_Single_Sep
          (Input, Token_Gap_Start (Prev), Token_First_Byte (Curr), 16#3A#)
      elsif Curr.Kind in Tok_Array_End | Tok_Object_End then
        All_Whitespace (Input, Token_Gap_Start (Prev), Token_First_Byte (Curr))
      else
        Has_Single_Sep
          (Input, Token_Gap_Start (Prev), Token_First_Byte (Curr), 16#2C#));

   procedure Lemma_Inter_Token_Gap_Ws
     (Input : Byte_Array;
      Prev  : Tape_Entry;
      Curr  : Tape_Entry)
   is
      pragma Unreferenced (Input, Prev, Curr);
   begin
      null;
   end Lemma_Inter_Token_Gap_Ws;

   procedure Lemma_Inter_Token_Gap_Sep
     (Input   : Byte_Array;
      Prev    : Tape_Entry;
      Curr    : Tape_Entry;
      Sep_Pos : Byte_Index;
      Sep     : Byte)
   is
   begin
      pragma Assert
        (Input (Sep_Pos) = Sep
         and then All_Whitespace (Input, Token_Gap_Start (Prev), Sep_Pos)
         and then All_Whitespace (Input, Sep_Pos + 1, Token_First_Byte (Curr)));
      pragma Assert
        (Has_Single_Sep
           (Input, Token_Gap_Start (Prev), Token_First_Byte (Curr), Sep));
   end Lemma_Inter_Token_Gap_Sep;

   procedure Lemma_Inter_Token_Gap_Same_Spans
     (Input : Byte_Array;
      Prev1 : Tape_Entry;
      Curr1 : Tape_Entry;
      Prev2 : Tape_Entry;
      Curr2 : Tape_Entry)
   is
      pragma Unreferenced (Input, Prev1, Curr1, Prev2, Curr2);
   begin
      null;
   end Lemma_Inter_Token_Gap_Same_Spans;

   procedure Lemma_Preserve_Inter_Token_Gaps
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count)
   is
      pragma Unreferenced (New_Len);
   begin
      for I in 0 .. Old_Len - 2 loop
         Lemma_Inter_Token_Gap_Same_Spans
           (Input,
            Tape_Old (I), Tape_Old (I + 1),
            Tape_New (I), Tape_New (I + 1));
         pragma Loop_Invariant
           (for all K in 0 .. I =>
              Token_First_Byte (Tape_New (K)) < Token_First_Byte (Tape_New (K + 1))
              and then Token_Gap_Start (Tape_New (K)) <= Token_First_Byte (Tape_New (K + 1))
              and then Valid_Inter_Token_Gap (Input, Tape_New (K), Tape_New (K + 1)));
      end loop;
   end Lemma_Preserve_Inter_Token_Gaps;

   function Key_Not_In_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count) return Boolean
   is
     (if Chain_Hd = No_Link then
        True
      else
        not Strings.Strings_Decode_Equal
              (Input,
               Tape (Chain_Hd).Start_Pos,
               Tape (Chain_Hd).Length,
               Start_P,
               Len)
        and then
          Key_Not_In_Chain
            (Input, Tape, Tape_Len,
             Tape (Chain_Hd).Link,
             Start_P, Len));

   function In_Key_Chain
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      Target   : Tape_Index) return Boolean
   is
     (if Chain_Hd = No_Link then
        False
      elsif Chain_Hd = Target then
        True
      else
        In_Key_Chain (Tape, Tape_Len, Tape (Chain_Hd).Link, Target));

   function Bloom_Covers_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter) return Boolean
   is
     (if Chain_Hd = No_Link then
        True
      else
        Bloom.May_Contain
          (F, Strings.Hash_Json_String
                (Input, Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length))
        and then
          Bloom_Covers_Chain
            (Input, Tape, Tape_Len, Tape (Chain_Hd).Link, F));

   function Valid_Array_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count) return Boolean
   is
     (if Cur = Stop then
        True
      else
        Cur < Stop
        and then Tape (Cur)'Initialized
        and then Is_Value_Start (Tape (Cur).Kind)
        and then
          (if Tape (Cur).Kind in Tok_Array_Start | Tok_Object_Start then
             Tape (Cur).Link /= No_Link
             and then Tape (Cur).Link > Cur
             and then Tape (Cur).Link < Stop)
        and then Valid_Array_Structure
                   (Tape, Tape_Len, Next_Node (Tape, Tape_Len, Cur), Stop));

   function Valid_Object_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index) return Boolean
   is
     (if Cur = Stop then
        True
      else
        Cur + 1 < Stop
        and then Tape (Cur)'Initialized
        and then Tape (Cur + 1)'Initialized
        and then Tape (Cur).Kind = Tok_Key
        and then Tape (Cur).Link = Prev_Key
        and then Is_Value_Start (Tape (Cur + 1).Kind)
        and then
          (if Tape (Cur + 1).Kind in Tok_Array_Start | Tok_Object_Start then
             Tape (Cur + 1).Link /= No_Link
             and then Tape (Cur + 1).Link > Cur + 1
             and then Tape (Cur + 1).Link < Stop)
        and then Valid_Object_Structure
                   (Tape, Tape_Len,
                    Next_Node (Tape, Tape_Len, Cur + 1),
                    Stop, Cur));

   function Valid_Object_Prefix
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index) return Boolean
   is
     (if Cur = Stop then
        Prev_Key = End_Key
      else
        Cur + 1 < Stop
        and then Tape (Cur)'Initialized
        and then Tape (Cur + 1)'Initialized
        and then Tape (Cur).Kind = Tok_Key
        and then Tape (Cur).Link = Prev_Key
        and then Is_Value_Start (Tape (Cur + 1).Kind)
        and then
          (if Tape (Cur + 1).Kind in Tok_Array_Start | Tok_Object_Start then
             Tape (Cur + 1).Link /= No_Link
             and then Tape (Cur + 1).Link > Cur + 1
             and then Tape (Cur + 1).Link < Stop)
        and then Valid_Object_Prefix
                   (Tape, Tape_Len,
                    Next_Node (Tape, Tape_Len, Cur + 1),
                    Stop, Cur, End_Key));

   function Is_Direct_Key_Of_Object
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      Target   : Tape_Index) return Boolean
   is
     (if Cur = Stop then
        False
      elsif Cur = Target then
        True
      else
        Is_Direct_Key_Of_Object
          (Tape, Tape_Len,
           Next_Node (Tape, Tape_Len, Cur + 1),
           Stop, Cur, Target));

   procedure Lemma_Empty_Structures
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Pos_Idx  : Tape_Count;
      F        : Bloom.Filter)
   is
   begin
      null;
   end Lemma_Empty_Structures;

   procedure Lemma_Key_Not_In_Empty_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
   is
   begin
      null;
   end Lemma_Key_Not_In_Empty_Chain;

   procedure Lemma_Key_Chain_Step
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      K        : Tape_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
   is
   begin
      null;
   end Lemma_Key_Chain_Step;

   procedure Lemma_Not_In_Chain_And_In_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      Target   : Tape_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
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
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key))
                               and then In_Key_Chain (Tape, Tape_Len, Chain_Hd, Target)
                               and then Key_Not_In_Chain
                                          (Input, Tape, Tape_Len, Chain_Hd, Start_P, Len),
     Post                   => Target < Tape_Len
                               and then Tape (Target).Kind = Tok_Key
                               and then not Strings.Strings_Decode_Equal
                                              (Input,
                                               Tape (Target).Start_Pos, Tape (Target).Length,
                                               Start_P, Len)
   is
   begin
      if Chain_Hd /= Target then
         Lemma_Not_In_Chain_And_In_Chain
           (Input, Tape, Tape_Len, Tape (Chain_Hd).Link, Target, Start_P, Len);
      end if;
   end Lemma_Not_In_Chain_And_In_Chain;

   procedure Lemma_Ancestor_In_Direct_Key_Chain
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      Ancestor : Tape_Index;
      Target   : Tape_Index)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Subprogram_Variant     => (Decreases => Stop - Cur),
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
                               and then Cur <= Stop
                               and then Stop <= Tape_Len
                               and then
                                 (Prev_Key = No_Link
                                  or else
                                    (Prev_Key < Cur
                                     and then Tape (Prev_Key).Kind = Tok_Key))
                               and then Valid_Object_Structure
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key)
                               and then In_Key_Chain (Tape, Tape_Len, Prev_Key, Ancestor)
                               and then Is_Direct_Key_Of_Object
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key, Target),
     Post                   => Target < Stop
                               and then Tape (Target).Kind = Tok_Key
                               and then In_Key_Chain
                                          (Tape, Tape_Len, Tape (Target).Link, Ancestor)
   is
   begin
      if Cur /= Target then
         Lemma_Ancestor_In_Direct_Key_Chain
           (Tape, Tape_Len, Next_Node (Tape, Tape_Len, Cur + 1), Stop,
            Cur, Ancestor, Target);
      end if;
   end Lemma_Ancestor_In_Direct_Key_Chain;

   procedure Lemma_Direct_Key_Ge_Cur
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      Target   : Tape_Index)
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
                               and then Valid_Object_Structure
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key)
                               and then Is_Direct_Key_Of_Object
                                          (Tape, Tape_Len, Cur, Stop, Prev_Key, Target),
     Post                   => Target >= Cur and then Target < Stop
   is
   begin
      pragma Unreferenced (Prev_Key);
      if Cur /= Target then
         Lemma_Direct_Key_Ge_Cur
           (Tape, Tape_Len, Next_Node (Tape, Tape_Len, Cur + 1), Stop, Cur, Target);
      end if;
   end Lemma_Direct_Key_Ge_Cur;

   procedure Lemma_Object_Direct_Keys_Pairwise_Distinct
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      K1, K2   : Tape_Index)
   is
      Next_C : Tape_Count;
   begin
      pragma Assert (Tape (Cur).Link = Prev_Key);
      Lemma_Direct_Key_Ge_Cur (Tape, Tape_Len, Cur, Stop, Prev_Key, K1);
      Next_C := Next_Node (Tape, Tape_Len, Cur + 1);
      if Cur = K1 then
         pragma Assert (In_Key_Chain (Tape, Tape_Len, K1, K1));
         Lemma_Ancestor_In_Direct_Key_Chain
           (Tape, Tape_Len, Next_C, Stop, K1, K1, K2);
         pragma Assert
           (Key_Not_In_Chain
              (Input, Tape, Tape_Len, Tape (K2).Link,
               Tape (K2).Start_Pos, Tape (K2).Length));
         Lemma_Not_In_Chain_And_In_Chain
           (Input, Tape, Tape_Len, Tape (K2).Link, K1,
            Tape (K2).Start_Pos, Tape (K2).Length);
      else
         pragma Assert (Cur < K1 and then Cur < K2);
         Lemma_Object_Direct_Keys_Pairwise_Distinct
           (Input, Tape, Tape_Len, Next_C, Stop, Cur, K1, K2);
      end if;
   end Lemma_Object_Direct_Keys_Pairwise_Distinct;

   procedure Lemma_Bloom_Miss_Not_In_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter;
      Start_P  : Byte_Count;
      Len      : Byte_Count;
      Key_H    : Unsigned_32)
   is
   begin
      if Chain_Hd /= No_Link then
         if Strings.Strings_Decode_Equal
              (Input, Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length, Start_P, Len)
         then
            Strings.Lemma_Equal_Strings_Same_Hash
              (Input, Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length, Start_P, Len);
         end if;
         Lemma_Bloom_Miss_Not_In_Chain
           (Input, Tape, Tape_Len, Tape (Chain_Hd).Link, F,
            Start_P, Len, Key_H);
      end if;
   end Lemma_Bloom_Miss_Not_In_Chain;

   procedure Lemma_Bloom_Insert_Chain
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Chain_Hd : Link_Index;
      F_Old    : Bloom.Filter;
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
                               and then
                                 (Chain_Hd = No_Link
                                  or else
                                    (Chain_Hd < Tape_Len
                                     and then Tape (Chain_Hd).Kind = Tok_Key))
                               and then Bloom_Covers_Chain
                                          (Input, Tape, Tape_Len, Chain_Hd, F_Old),
     Post                   => Bloom_Covers_Chain
                                 (Input, Tape, Tape_Len,
                                  Chain_Hd, Bloom.Insert (F_Old, Key_H))
   is
   begin
      if Chain_Hd /= No_Link then
         Bloom.Lemma_Insert_Monotone
           (F_Old, Key_H,
            Strings.Hash_Json_String
              (Input, Tape (Chain_Hd).Start_Pos, Tape (Chain_Hd).Length));
         Lemma_Bloom_Insert_Chain
           (Input, Tape, Tape_Len, Tape (Chain_Hd).Link, F_Old, Key_H);
      end if;
   end Lemma_Bloom_Insert_Chain;

   procedure Lemma_Bloom_Insert_Covers
     (Input    : Byte_Array;
      Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      New_Key  : Tape_Index;
      F_Old    : Bloom.Filter;
      Key_H    : Unsigned_32)
   is
   begin
      Lemma_Bloom_Insert_Chain
        (Input, Tape, Tape_Len, Tape (New_Key).Link, F_Old, Key_H);
   end Lemma_Bloom_Insert_Covers;

   procedure Lemma_Bloom_Frame
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Chain_Hd : Link_Index;
      F        : Bloom.Filter)
   is
   begin
      if Chain_Hd /= No_Link then
         Lemma_Bloom_Frame
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Tape_Old (Chain_Hd).Link, F);
      end if;
   end Lemma_Bloom_Frame;

   procedure Lemma_Key_Chain_Frame
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Chain_Hd : Link_Index;
      Start_P  : Byte_Count;
      Len      : Byte_Count)
   is
   begin
      if Chain_Hd /= No_Link then
         Lemma_Key_Chain_Frame
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            Tape_Old (Chain_Hd).Link, Start_P, Len);
      end if;
   end Lemma_Key_Chain_Frame;

   procedure Lemma_All_Keys_Frame
     (Input    : Byte_Array;
      Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count)
   is
   begin
      for I in 0 .. Old_Len - 1 loop
         if Tape_Old (I).Kind = Tok_Key then
            Lemma_Key_Chain_Frame
              (Input, Tape_Old, Tape_New, Old_Len, New_Len,
               Tape_Old (I).Link,
               Tape_Old (I).Start_Pos,
               Tape_Old (I).Length);
         end if;
         pragma Loop_Invariant
           (for all K in 0 .. I =>
              (if Tape_New (K).Kind = Tok_Key and then Tape_Old (K).Kind = Tok_Key then
                 Key_Not_In_Chain
                   (Input, Tape_New, New_Len,
                    Tape_New (K).Link,
                    Tape_New (K).Start_Pos,
                    Tape_New (K).Length)));
      end loop;
   end Lemma_All_Keys_Frame;

   procedure Lemma_Array_Structure_Frame
     (Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count)
   is
   begin
      if Cur < Stop then
         Lemma_Array_Structure_Frame
           (Tape_Old, Tape_New, Old_Len, New_Len,
            Next_Node (Tape_Old, Old_Len, Cur), Stop);
      end if;
   end Lemma_Array_Structure_Frame;

   procedure Lemma_Object_Structure_Frame
     (Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index)
   is
   begin
      pragma Unreferenced (Prev_Key);
      if Cur < Stop then
         Lemma_Object_Structure_Frame
           (Tape_Old, Tape_New, Old_Len, New_Len,
            Next_Node (Tape_Old, Old_Len, Cur + 1), Stop, Cur);
      end if;
   end Lemma_Object_Structure_Frame;

   procedure Lemma_Object_Prefix_Frame
     (Tape_Old : Tape_Array;
      Tape_New : Tape_Array;
      Old_Len  : Tape_Count;
      New_Len  : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index)
   is
   begin
      pragma Unreferenced (Prev_Key);
      if Cur < Stop then
         Lemma_Object_Prefix_Frame
           (Tape_Old, Tape_New, Old_Len, New_Len,
            Next_Node (Tape_Old, Old_Len, Cur + 1), Stop, Cur, End_Key);
      end if;
   end Lemma_Object_Prefix_Frame;

   procedure Lemma_Prefix_To_Object_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index)
   is
   begin
      pragma Unreferenced (Prev_Key);
      if Cur < Stop then
         Lemma_Prefix_To_Object_Structure
           (Tape, Tape_Len, Next_Node (Tape, Tape_Len, Cur + 1), Stop, Cur, End_Key);
      end if;
   end Lemma_Prefix_To_Object_Structure;

   procedure Lemma_Extend_Array_Structure
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      New_Stop : Tape_Count)
   is
   begin
      if Cur < Stop then
         Lemma_Extend_Array_Structure
           (Tape, Tape_Len, Next_Node (Tape, Tape_Len, Cur), Stop, New_Stop);
      end if;
   end Lemma_Extend_Array_Structure;

   procedure Lemma_Extend_Object_Prefix
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count;
      Cur      : Tape_Count;
      Stop     : Tape_Count;
      New_Stop : Tape_Count;
      Prev_Key : Link_Index;
      End_Key  : Link_Index)
   is
   begin
      pragma Unreferenced (Prev_Key);
      if Cur < Stop then
         Lemma_Extend_Object_Prefix
           (Tape, Tape_Len, Next_Node (Tape, Tape_Len, Cur + 1), Stop, New_Stop,
            Cur, End_Key);
      end if;
   end Lemma_Extend_Object_Prefix;

   procedure Lemma_Preserve_Closed_Structures
     (Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Ignore_Idx : Link_Index)
   is
   begin
      for I in 0 .. Old_Len - 1 loop
         if I /= Ignore_Idx and then Tape_Old (I).Link /= No_Link then
            if Tape_Old (I).Kind = Tok_Array_Start then
               Lemma_Array_Structure_Frame
                 (Tape_Old, Tape_New, Old_Len, New_Len, I + 1, Tape_Old (I).Link);
            elsif Tape_Old (I).Kind = Tok_Object_Start then
               Lemma_Object_Structure_Frame
                 (Tape_Old, Tape_New, Old_Len, New_Len, I + 1, Tape_Old (I).Link, No_Link);
            end if;
         end if;
         pragma Loop_Invariant
           (for all K in 0 .. I =>
              (if K /= Ignore_Idx and then Tape_Old (K).Kind = Tok_Array_Start
                 and then Tape_Old (K).Link /= No_Link
               then
                 Valid_Array_Structure (Tape_New, New_Len, K + 1, Tape_New (K).Link)
               elsif K /= Ignore_Idx and then Tape_Old (K).Kind = Tok_Object_Start
                 and then Tape_Old (K).Link /= No_Link
               then
                 Valid_Object_Structure
                   (Tape_New, New_Len, K + 1, Tape_New (K).Link, No_Link)));
      end loop;
   end Lemma_Preserve_Closed_Structures;

end Spark_Json.Proof_Model;
