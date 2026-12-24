pragma SPARK_Mode (On);

package body Spark_Json.Parser_State is

   function Is_On_Stack
     (Open_Stack : Open_Stack_Array;
      Depth      : Depth_Range;
      Idx        : Tape_Index) return Boolean
   is
     (for some D in 1 .. Depth => Open_Stack (D).Start_Tape = Idx)
   with Ghost;

   function Key_Not_In_Top
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Key_Stack : Key_Stack_Array;
      Depth     : Depth_Range;
      Start_P   : Byte_Count;
      Len       : Byte_Count) return Boolean
   is
     (Valid_Key_Links (Input, Tape, Tape_Len)
      and then
        (Key_Stack (Depth).Last_Key_Idx = No_Link
         or else
           (Key_Stack (Depth).Last_Key_Idx < Tape_Len
            and then Tape (Key_Stack (Depth).Last_Key_Idx).Kind = Tok_Key))
      and then Key_Not_In_Chain
                 (Input, Tape, Tape_Len,
                  Key_Stack (Depth).Last_Key_Idx, Start_P, Len));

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
   is
     (Valid_Key_Links (Input, Tape, Tape_Len)
      and then
        (for all D in 1 .. Depth =>
           Open_Stack (D).Start_Tape < Tape_Len
           and then Open_Stack (D).Start_Byte < Pos
           and then Tape (Open_Stack (D).Start_Tape).Kind =
                      (if Open_Stack (D).Kind = Container_Array then Tok_Array_Start
                       else Tok_Object_Start)
           and then Tape (Open_Stack (D).Start_Tape).Link = No_Link
           and then Tape (Open_Stack (D).Start_Tape).Start_Pos = Open_Stack (D).Start_Byte
           and then
             (Key_Stack (D).Last_Key_Idx = No_Link
              or else
                (Key_Stack (D).Last_Key_Idx < Tape_Len
                 and then Tape (Key_Stack (D).Last_Key_Idx).Kind = Tok_Key))
           and then
             (if Check_Dup then
                Bloom_Covers_Chain
                  (Input, Tape, Tape_Len,
                   Key_Stack (D).Last_Key_Idx,
                   Key_Stack (D).Key_Bloom))
           and then GStack (D).Done_End >= Open_Stack (D).Start_Tape + 1
           and then GStack (D).Done_End <= Tape_Len
           and then
             (if Open_Stack (D).Kind = Container_Array then
                not GStack (D).Has_Key
                and then Valid_Array_Structure
                           (Tape, Tape_Len,
                            Open_Stack (D).Start_Tape + 1, GStack (D).Done_End)
              else
                Valid_Object_Prefix
                  (Tape, Tape_Len,
                   Open_Stack (D).Start_Tape + 1, GStack (D).Done_End,
                   No_Link, GStack (D).Done_Key)
                and then
                  (if GStack (D).Has_Key then
                     GStack (D).Cur_Key = GStack (D).Done_End
                     and then GStack (D).Cur_Key < Tape_Len
                     and then Tape (GStack (D).Cur_Key).Kind = Tok_Key
                     and then Tape (GStack (D).Cur_Key).Link = GStack (D).Done_Key
                     and then Key_Stack (D).Last_Key_Idx = GStack (D).Cur_Key
                   else
                     Key_Stack (D).Last_Key_Idx = GStack (D).Done_Key))
           and then
             (for all J in Open_Stack (D).Start_Tape + 1 .. Tape_Len - 1 =>
                Token_First_Byte (Tape (J)) > Open_Stack (D).Start_Byte
                and then
                  (if Tape (J).Kind in Tok_Array_Start | Tok_Array_End
                                     | Tok_Object_Start | Tok_Object_End
                     and then Tape (J).Link /= No_Link
                   then
                     Tape (J).Link > Open_Stack (D).Start_Tape
                     and then Tape (J).Link < Tape_Len)))
      and then
        (for all D in 1 .. Depth - 1 =>
           Open_Stack (D).Start_Tape < Open_Stack (D + 1).Start_Tape
           and then
             (if Open_Stack (D).Kind = Container_Array then
                GStack (D).Done_End = Open_Stack (D + 1).Start_Tape
              else
                GStack (D).Has_Key
                and then GStack (D).Cur_Key + 1 = Open_Stack (D + 1).Start_Tape))
      and then
        (for all D1 in 1 .. Depth =>
           (for all D2 in D1 + 1 .. Depth =>
              Open_Stack (D1).Start_Tape < Open_Stack (D2).Start_Tape))
      and then
        (if Depth >= 1 then Open_Stack (1).Start_Tape = 0));

   function Partial_Tape_Valid
     (Input             : Byte_Array;
      Tape              : Tape_Array;
      Tape_Len          : Tape_Count;
      Pos               : Byte_Count;
      Open_Stack        : Open_Stack_Array;
      Depth             : Depth_Range;
      Check_Unique_Keys : Boolean) return Boolean
   is
     (Valid_Key_Links (Input, Tape, Tape_Len)
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           Token_Last_Byte (Tape (I)) < Pos)
      and then
        (for all I in 0 .. Tape_Len - 2 =>
           Token_First_Byte (Tape (I)) < Token_First_Byte (Tape (I + 1))
           and then Token_Gap_Start (Tape (I)) <= Token_First_Byte (Tape (I + 1))
           and then Valid_Inter_Token_Gap (Input, Tape (I), Tape (I + 1)))
      and then
        (for all I in 0 .. Tape_Len - 1 =>
           (case Tape (I).Kind is
              when Tok_Array_Start =>
                (if Tape (I).Link = No_Link then
                   Is_On_Stack (Open_Stack, Depth, I)
                   and then Token_Content_Valid (Input, Tape (I), Closed => False)
                 else
                   not Is_On_Stack (Open_Stack, Depth, I)
                   and then Token_Content_Valid (Input, Tape (I), Closed => True)
                   and then Tape (I).Link > I
                   and then Tape (I).Link < Tape_Len
                   and then Tape (Tape (I).Link).Kind = Tok_Array_End
                   and then Tape (Tape (I).Link).Link = I
                   and then Token_Last_Byte (Tape (I)) = Tape (Tape (I).Link).Start_Pos
                   and then Valid_Array_Structure (Tape, Tape_Len, I + 1, Tape (I).Link)
                   and then
                     (for all J in I + 1 .. Tape (I).Link - 1 =>
                        Token_First_Byte (Tape (J)) > Tape (I).Start_Pos
                        and then Token_Last_Byte (Tape (J)) < Tape (Tape (I).Link).Start_Pos
                        and then
                          (if Tape (J).Kind in Tok_Array_Start | Tok_Array_End
                                             | Tok_Object_Start | Tok_Object_End
                           then
                             Tape (J).Link > I
                             and then Tape (J).Link < Tape (I).Link))),
              when Tok_Array_End =>
                Token_Content_Valid (Input, Tape (I), Closed => True)
                and then Tape (I).Link /= No_Link
                and then Tape (I).Link < I
                and then Tape (Tape (I).Link).Kind = Tok_Array_Start
                and then Tape (Tape (I).Link).Link = I,
              when Tok_Object_Start =>
                (if Tape (I).Link = No_Link then
                   Is_On_Stack (Open_Stack, Depth, I)
                   and then Token_Content_Valid (Input, Tape (I), Closed => False)
                 else
                   not Is_On_Stack (Open_Stack, Depth, I)
                   and then Token_Content_Valid (Input, Tape (I), Closed => True)
                   and then Tape (I).Link > I
                   and then Tape (I).Link < Tape_Len
                   and then Tape (Tape (I).Link).Kind = Tok_Object_End
                   and then Tape (Tape (I).Link).Link = I
                   and then Token_Last_Byte (Tape (I)) = Tape (Tape (I).Link).Start_Pos
                   and then Valid_Object_Structure
                              (Tape, Tape_Len, I + 1, Tape (I).Link, No_Link)
                   and then
                     (for all J in I + 1 .. Tape (I).Link - 1 =>
                        Token_First_Byte (Tape (J)) > Tape (I).Start_Pos
                        and then Token_Last_Byte (Tape (J)) < Tape (Tape (I).Link).Start_Pos
                        and then
                          (if Tape (J).Kind in Tok_Array_Start | Tok_Array_End
                                             | Tok_Object_Start | Tok_Object_End
                           then
                             Tape (J).Link > I
                             and then Tape (J).Link < Tape (I).Link))),
              when Tok_Object_End =>
                Token_Content_Valid (Input, Tape (I), Closed => True)
                and then Tape (I).Link /= No_Link
                and then Tape (I).Link < I
                and then Tape (Tape (I).Link).Kind = Tok_Object_Start
                and then Tape (Tape (I).Link).Link = I,
              when others =>
                Token_Content_Valid (Input, Tape (I), Closed => True)))
      and then
        (if Check_Unique_Keys then
           All_Keys_Unique_In_Objects (Input, Tape, Tape_Len)));

   procedure Preserve_Stack_Frames
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      New_Len    : Tape_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Max_D      : Depth_Range;
      Check_Dup  : Boolean;
      Ignore_Idx : Link_Index)
   with
     Ghost,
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
                                    (if K /= Ignore_Idx then Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (K).Kind = Tok_Key then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 (for all D in 1 .. Max_D =>
                                    Open_Stack (D).Start_Tape < Old_Len
                                    and then GStack (D).Done_End >= Open_Stack (D).Start_Tape + 1
                                    and then GStack (D).Done_End <= Old_Len
                                    and then not (Ignore_Idx in
                                      Open_Stack (D).Start_Tape + 1 .. GStack (D).Done_End - 1)
                                    and then
                                      (Key_Stack (D).Last_Key_Idx = No_Link
                                       or else
                                         (Key_Stack (D).Last_Key_Idx < Old_Len
                                          and then
                                            Tape_Old (Key_Stack (D).Last_Key_Idx).Kind = Tok_Key))
                                    and then
                                      (if Check_Dup then
                                         Bloom_Covers_Chain
                                           (Input, Tape_Old, Old_Len,
                                            Key_Stack (D).Last_Key_Idx,
                                            Key_Stack (D).Key_Bloom))
                                    and then
                                      (if Open_Stack (D).Kind = Container_Array then
                                         Valid_Array_Structure
                                           (Tape_Old, Old_Len,
                                            Open_Stack (D).Start_Tape + 1, GStack (D).Done_End)
                                       else
                                         Valid_Object_Prefix
                                           (Tape_Old, Old_Len,
                                            Open_Stack (D).Start_Tape + 1, GStack (D).Done_End,
                                            No_Link, GStack (D).Done_Key))),
     Post                   =>
       (for all D in 1 .. Max_D =>
          (if Check_Dup then
             Bloom_Covers_Chain
               (Input, Tape_New, New_Len,
                Key_Stack (D).Last_Key_Idx,
                Key_Stack (D).Key_Bloom))
          and then
            (if Open_Stack (D).Kind = Container_Array then
               Valid_Array_Structure
                 (Tape_New, New_Len, Open_Stack (D).Start_Tape + 1, GStack (D).Done_End)
             else
               Valid_Object_Prefix
                 (Tape_New, New_Len,
                  Open_Stack (D).Start_Tape + 1, GStack (D).Done_End,
                  No_Link, GStack (D).Done_Key)))
   is
   begin
      for D in 1 .. Max_D loop
         if Check_Dup then
            Lemma_Bloom_Frame
              (Input, Tape_Old, Tape_New, Old_Len, New_Len,
               Key_Stack (D).Last_Key_Idx, Key_Stack (D).Key_Bloom);
         end if;
         if Open_Stack (D).Kind = Container_Array then
            Lemma_Array_Structure_Frame
              (Tape_Old, Tape_New, Old_Len, New_Len,
               Open_Stack (D).Start_Tape + 1, GStack (D).Done_End);
         else
            Lemma_Object_Prefix_Frame
              (Tape_Old, Tape_New, Old_Len, New_Len,
               Open_Stack (D).Start_Tape + 1, GStack (D).Done_End,
               No_Link, GStack (D).Done_Key);
         end if;
         pragma Loop_Invariant
           (for all J in 1 .. D =>
              (if Check_Dup then
                 Bloom_Covers_Chain
                   (Input, Tape_New, New_Len,
                    Key_Stack (J).Last_Key_Idx,
                    Key_Stack (J).Key_Bloom))
              and then
                (if Open_Stack (J).Kind = Container_Array then
                   Valid_Array_Structure
                     (Tape_New, New_Len, Open_Stack (J).Start_Tape + 1, GStack (J).Done_End)
                 else
                   Valid_Object_Prefix
                     (Tape_New, New_Len,
                      Open_Stack (J).Start_Tape + 1, GStack (J).Done_End,
                      No_Link, GStack (J).Done_Key)));
      end loop;
   end Preserve_Stack_Frames;

   procedure Lemma_Init_Empty
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Check_Dup  : Boolean)
   is
   begin
      null;
   end Lemma_Init_Empty;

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
   is
   begin
      null;
   end Lemma_Advance_Pos;

   procedure Lemma_Extract_Top_Key_Chain
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Pos        : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack     : Ghost_Stack_Array;
      Depth      : Depth_Range)
   is
   begin
      null;
   end Lemma_Extract_Top_Key_Chain;

   procedure Lemma_Wrap_Key_Not_In_Top
     (Input     : Byte_Array;
      Tape      : Tape_Array;
      Tape_Len  : Tape_Count;
      Key_Stack : Key_Stack_Array;
      Depth     : Depth_Range;
      Start_P   : Byte_Count;
      Len       : Byte_Count)
   is
   begin
      null;
   end Lemma_Wrap_Key_Not_In_Top;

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
   is
   begin
      null;
   end Lemma_Extract_Top_Open_Frame;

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
   is
      K : Link_Index := Chain_Hd;
   begin
      if not Bloom.May_Contain (F, Key_H) then
         Lemma_Bloom_Miss_Not_In_Chain
           (Input, Tape, Tape_Len, Chain_Hd, F, Start_P, Len, Key_H);
         return False;
      end if;

      while K /= No_Link loop
         pragma Loop_Invariant (K < Tape_Len and then Tape (K).Kind = Tok_Key);
         pragma Loop_Invariant
           (Key_Not_In_Chain (Input, Tape, Tape_Len, Chain_Hd, Start_P, Len)
            = Key_Not_In_Chain (Input, Tape, Tape_Len, K, Start_P, Len));
         pragma Loop_Variant (Decreases => K);

         Lemma_Key_Chain_Step (Input, Tape, Tape_Len, K, Start_P, Len);

         if Strings.Json_Strings_Equal
              (Input,
               Tape (K).Start_Pos,
               Tape (K).Length,
               Has_Escape_Flag (Tape (K).Flags),
               Start_P, Len, Has_Esc)
         then
            return True;
         end if;

         K := Tape (K).Link;
      end loop;

      Lemma_Key_Not_In_Empty_Chain (Input, Tape, Tape_Len, Start_P, Len);
      return False;
   end Has_Duplicate_Key;

   procedure Lemma_Append_Preserves_Partial_Tape
     (Input     : Byte_Array;
      Tape_Old  : Tape_Array;
      Tape_New  : Tape_Array;
      Old_Len   : Tape_Count;
      Old_Pos   : Byte_Count;
      New_Pos   : Byte_Count;
      Open_Old  : Open_Stack_Array;
      Open_New  : Open_Stack_Array;
      Old_Depth : Depth_Range;
      New_Depth : Depth_Range;
      Check_Dup : Boolean)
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
                               and then Old_Pos <= New_Pos
                               and then New_Pos <= Input'Length
                               and then Partial_Tape_Valid
                                          (Input, Tape_Old, Old_Len, Old_Pos,
                                           Open_Old, Old_Depth, Check_Dup)
                               and then Valid_Key_Links (Input, Tape_New, Old_Len + 1)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    Tape_New (K)'Initialized
                                    and then Tape_New (K) = Tape_Old (K))
                               and then Tape_New (Old_Len)'Initialized
                               and then Token_In_Bounds (Input, Tape_New (Old_Len))
                               and then Token_Last_Byte (Tape_New (Old_Len)) < New_Pos
                               and then Tape_New (Old_Len).Kind not in
                                          Tok_Array_End | Tok_Object_End
                               and then
                                 (if Tape_New (Old_Len).Kind in
                                       Tok_Array_Start | Tok_Object_Start
                                  then
                                    Tape_New (Old_Len).Link = No_Link
                                    and then Is_On_Stack (Open_New, New_Depth, Old_Len)
                                    and then Token_Content_Valid
                                               (Input, Tape_New (Old_Len), Closed => False)
                                  else
                                    Token_Content_Valid
                                      (Input, Tape_New (Old_Len), Closed => True))
                               and then
                                 (for all I in 0 .. Old_Len - 1 =>
                                    Is_On_Stack (Open_New, New_Depth, I) =
                                      Is_On_Stack (Open_Old, Old_Depth, I))
                               and then
                                 (for all I in 0 .. Old_Len - 1 =>
                                    Token_First_Byte (Tape_New (I)) <
                                      Token_First_Byte (Tape_New (I + 1))
                                    and then Token_Gap_Start (Tape_New (I)) <=
                                      Token_First_Byte (Tape_New (I + 1))
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_New (I), Tape_New (I + 1)))
                               and then
                                 (for all I in 0 .. Old_Len - 1 =>
                                    (if Tape_Old (I).Kind = Tok_Array_Start
                                       and then Tape_Old (I).Link /= No_Link
                                     then
                                       Valid_Array_Structure
                                         (Tape_New, Old_Len + 1, I + 1, Tape_New (I).Link)
                                     elsif Tape_Old (I).Kind = Tok_Object_Start
                                       and then Tape_Old (I).Link /= No_Link
                                     then
                                       Valid_Object_Structure
                                         (Tape_New, Old_Len + 1, I + 1, Tape_New (I).Link, No_Link)))
                               and then
                                 (if Check_Dup then
                                    All_Keys_Unique_In_Objects (Input, Tape_New, Old_Len + 1)),
     Post                   => Partial_Tape_Valid
                                 (Input, Tape_New, Old_Len + 1, New_Pos,
                                  Open_New, New_Depth, Check_Dup)
   is
      pragma Unreferenced (Old_Pos);
      New_Len : constant Tape_Count := Old_Len + 1;
   begin
      pragma Assert
        (for all I in 0 .. New_Len - 1 =>
           Token_Last_Byte (Tape_New (I)) < New_Pos);
      for I in 0 .. Old_Len - 1 loop
         pragma Assert (Tape_New (I) = Tape_Old (I));
         pragma Assert
           (Is_On_Stack (Open_New, New_Depth, I) = Is_On_Stack (Open_Old, Old_Depth, I));
         if Tape_New (I).Kind in Tok_Array_Start | Tok_Object_Start
           and then Tape_New (I).Link /= No_Link
         then
            pragma Assert
              (for all J in I + 1 .. Tape_New (I).Link - 1 =>
                 Tape_New (J) = Tape_Old (J));
         end if;
         pragma Loop_Invariant
           (for all K in 0 .. I =>
              (case Tape_New (K).Kind is
                 when Tok_Array_Start =>
                   (if Tape_New (K).Link = No_Link then
                      Is_On_Stack (Open_New, New_Depth, K)
                      and then Token_Content_Valid (Input, Tape_New (K), Closed => False)
                    else
                      not Is_On_Stack (Open_New, New_Depth, K)
                      and then Token_Content_Valid (Input, Tape_New (K), Closed => True)
                      and then Tape_New (K).Link > K
                      and then Tape_New (K).Link < New_Len
                      and then Tape_New (Tape_New (K).Link).Kind = Tok_Array_End
                      and then Tape_New (Tape_New (K).Link).Link = K
                      and then Token_Last_Byte (Tape_New (K)) =
                                 Tape_New (Tape_New (K).Link).Start_Pos
                      and then Valid_Array_Structure (Tape_New, New_Len, K + 1, Tape_New (K).Link)
                      and then
                        (for all J in K + 1 .. Tape_New (K).Link - 1 =>
                           Token_First_Byte (Tape_New (J)) > Tape_New (K).Start_Pos
                           and then Token_Last_Byte (Tape_New (J)) <
                                      Tape_New (Tape_New (K).Link).Start_Pos
                           and then
                             (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                                    | Tok_Object_Start | Tok_Object_End
                              then
                                Tape_New (J).Link > K
                                and then Tape_New (J).Link < Tape_New (K).Link))),
                 when Tok_Array_End =>
                   Token_Content_Valid (Input, Tape_New (K), Closed => True)
                   and then Tape_New (K).Link /= No_Link
                   and then Tape_New (K).Link < K
                   and then Tape_New (Tape_New (K).Link).Kind = Tok_Array_Start
                   and then Tape_New (Tape_New (K).Link).Link = K,
                 when Tok_Object_Start =>
                   (if Tape_New (K).Link = No_Link then
                      Is_On_Stack (Open_New, New_Depth, K)
                      and then Token_Content_Valid (Input, Tape_New (K), Closed => False)
                    else
                      not Is_On_Stack (Open_New, New_Depth, K)
                      and then Token_Content_Valid (Input, Tape_New (K), Closed => True)
                      and then Tape_New (K).Link > K
                      and then Tape_New (K).Link < New_Len
                      and then Tape_New (Tape_New (K).Link).Kind = Tok_Object_End
                      and then Tape_New (Tape_New (K).Link).Link = K
                      and then Token_Last_Byte (Tape_New (K)) =
                                 Tape_New (Tape_New (K).Link).Start_Pos
                      and then Valid_Object_Structure
                                 (Tape_New, New_Len, K + 1, Tape_New (K).Link, No_Link)
                      and then
                        (for all J in K + 1 .. Tape_New (K).Link - 1 =>
                           Token_First_Byte (Tape_New (J)) > Tape_New (K).Start_Pos
                           and then Token_Last_Byte (Tape_New (J)) <
                                      Tape_New (Tape_New (K).Link).Start_Pos
                           and then
                             (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                                    | Tok_Object_Start | Tok_Object_End
                              then
                                Tape_New (J).Link > K
                                and then Tape_New (J).Link < Tape_New (K).Link))),
                 when Tok_Object_End =>
                   Token_Content_Valid (Input, Tape_New (K), Closed => True)
                   and then Tape_New (K).Link /= No_Link
                   and then Tape_New (K).Link < K
                   and then Tape_New (Tape_New (K).Link).Kind = Tok_Object_Start
                   and then Tape_New (Tape_New (K).Link).Link = K,
                 when others =>
                   Token_Content_Valid (Input, Tape_New (K), Closed => True)));
      end loop;
   end Lemma_Append_Preserves_Partial_Tape;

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
   is
      pragma Unreferenced (Root_First);
      New_Len : constant Tape_Count := Old_Len + 1;
   begin
      pragma Assert (Valid_Key_Links (Input, Tape_New, New_Len));
      Lemma_Preserve_Closed_Structures (Tape_Old, Tape_New, Old_Len, New_Len, No_Link);
      Lemma_Preserve_Inter_Token_Gaps (Input, Tape_Old, Tape_New, Old_Len, New_Len);
      if Old_Len >= 1 then
         pragma Assert
           (Token_First_Byte (Tape_New (Old_Len - 1)) < Token_First_Byte (Tape_New (Old_Len))
            and then Token_Gap_Start (Tape_New (Old_Len - 1)) <=
                       Token_First_Byte (Tape_New (Old_Len))
            and then Valid_Inter_Token_Gap (Input, Tape_New (Old_Len - 1), Tape_New (Old_Len)));
      end if;
      pragma Assert
        (for all I in 0 .. New_Len - 2 =>
           Token_First_Byte (Tape_New (I)) < Token_First_Byte (Tape_New (I + 1))
           and then Token_Gap_Start (Tape_New (I)) <= Token_First_Byte (Tape_New (I + 1))
           and then Valid_Inter_Token_Gap (Input, Tape_New (I), Tape_New (I + 1)));
      Preserve_Stack_Frames
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Open_Stack, Key_Old, GStack, Depth, Check_Dup, No_Link);

      if Check_Dup then
         Lemma_All_Keys_Frame (Input, Tape_Old, Tape_New, Old_Len, New_Len);
         Lemma_Key_Chain_Frame
           (Input, Tape_Old, Tape_New, Old_Len, New_Len,
            E.Link, E.Start_Pos, E.Length);
         pragma Assert (All_Keys_Unique_In_Objects (Input, Tape_New, New_Len));
         Lemma_Bloom_Insert_Covers
           (Input, Tape_New, New_Len, Old_Len, Key_Old (Depth).Key_Bloom, Key_H);
      end if;

      Lemma_Append_Preserves_Partial_Tape
        (Input, Tape_Old, Tape_New, Old_Len, Pos, Token_Last_Byte (E) + 1,
         Open_Stack, Open_Stack, Depth, Depth, Check_Dup);

      GStack (Depth).Has_Key := True;
      GStack (Depth).Cur_Key := Old_Len;

      for D in 1 .. Depth loop
         pragma Assert
           (for all J in Open_Stack (D).Start_Tape + 1 .. New_Len - 1 =>
              Token_First_Byte (Tape_New (J)) > Open_Stack (D).Start_Byte
              and then
                (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                       | Tok_Object_Start | Tok_Object_End
                   and then Tape_New (J).Link /= No_Link
                 then
                   Tape_New (J).Link > Open_Stack (D).Start_Tape
                   and then Tape_New (J).Link < New_Len));
         pragma Loop_Invariant
           (for all K in 1 .. D =>
              Open_Stack (K).Start_Tape < New_Len
              and then Open_Stack (K).Start_Byte < Token_Last_Byte (E) + 1
              and then Tape_New (Open_Stack (K).Start_Tape).Kind =
                         (if Open_Stack (K).Kind = Container_Array then Tok_Array_Start
                          else Tok_Object_Start)
              and then Tape_New (Open_Stack (K).Start_Tape).Link = No_Link
              and then Tape_New (Open_Stack (K).Start_Tape).Start_Pos = Open_Stack (K).Start_Byte
              and then
                (Key_New (K).Last_Key_Idx = No_Link
                 or else
                   (Key_New (K).Last_Key_Idx < New_Len
                    and then Tape_New (Key_New (K).Last_Key_Idx).Kind = Tok_Key))
              and then
                (if Check_Dup then
                   Bloom_Covers_Chain
                     (Input, Tape_New, New_Len,
                      Key_New (K).Last_Key_Idx,
                      Key_New (K).Key_Bloom))
              and then GStack (K).Done_End >= Open_Stack (K).Start_Tape + 1
              and then GStack (K).Done_End <= New_Len
              and then
                (if Open_Stack (K).Kind = Container_Array then
                   not GStack (K).Has_Key
                   and then Valid_Array_Structure
                              (Tape_New, New_Len,
                               Open_Stack (K).Start_Tape + 1, GStack (K).Done_End)
                 else
                   Valid_Object_Prefix
                     (Tape_New, New_Len,
                      Open_Stack (K).Start_Tape + 1, GStack (K).Done_End,
                      No_Link, GStack (K).Done_Key)
                   and then
                     (if GStack (K).Has_Key then
                        GStack (K).Cur_Key = GStack (K).Done_End
                        and then GStack (K).Cur_Key < New_Len
                        and then Tape_New (GStack (K).Cur_Key).Kind = Tok_Key
                        and then Tape_New (GStack (K).Cur_Key).Link = GStack (K).Done_Key
                        and then Key_New (K).Last_Key_Idx = GStack (K).Cur_Key
                      else
                        Key_New (K).Last_Key_Idx = GStack (K).Done_Key))
              and then
                (for all J in Open_Stack (K).Start_Tape + 1 .. New_Len - 1 =>
                   Token_First_Byte (Tape_New (J)) > Open_Stack (K).Start_Byte
                   and then
                     (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                            | Tok_Object_Start | Tok_Object_End
                        and then Tape_New (J).Link /= No_Link
                      then
                        Tape_New (J).Link > Open_Stack (K).Start_Tape
                        and then Tape_New (J).Link < New_Len)));
      end loop;
   end Lemma_After_Append_Key;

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
   is
      pragma Unreferenced (Pos, Root_First);
      New_Len : constant Tape_Count := Old_Len + 1;
   begin
      pragma Assert (Valid_Key_Links (Input, Tape_New, New_Len));
      Lemma_Preserve_Closed_Structures (Tape_Old, Tape_New, Old_Len, New_Len, No_Link);
      Lemma_Preserve_Inter_Token_Gaps (Input, Tape_Old, Tape_New, Old_Len, New_Len);
      if Old_Len >= 1 then
         pragma Assert
           (Token_First_Byte (Tape_New (Old_Len - 1)) < Token_First_Byte (Tape_New (Old_Len))
            and then Token_Gap_Start (Tape_New (Old_Len - 1)) <=
                       Token_First_Byte (Tape_New (Old_Len))
            and then Valid_Inter_Token_Gap (Input, Tape_New (Old_Len - 1), Tape_New (Old_Len)));
      end if;
      pragma Assert
        (for all I in 0 .. New_Len - 2 =>
           Token_First_Byte (Tape_New (I)) < Token_First_Byte (Tape_New (I + 1))
           and then Token_Gap_Start (Tape_New (I)) <= Token_First_Byte (Tape_New (I + 1))
           and then Valid_Inter_Token_Gap (Input, Tape_New (I), Tape_New (I + 1)));
      Preserve_Stack_Frames
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Open_Stack, Key_Stack, GStack, Depth, Check_Dup, No_Link);
      if Check_Dup then
         Lemma_All_Keys_Frame (Input, Tape_Old, Tape_New, Old_Len, New_Len);
      end if;

      if Depth >= 1 then
         if Open_Stack (Depth).Kind = Container_Array then
            Lemma_Extend_Array_Structure
              (Tape_New, New_Len, Open_Stack (Depth).Start_Tape + 1, Old_Len, New_Len);
            GStack (Depth).Done_End := New_Len;
         else
            pragma Assert (GStack (Depth).Cur_Key = GStack (Depth).Done_End);
            pragma Assert (GStack (Depth).Done_End + 1 = Old_Len);
            pragma Assert (Tape_New (Old_Len) = E);
            pragma Assert (Is_Value_Start (Tape_New (GStack (Depth).Done_End + 1).Kind));
            Lemma_Extend_Object_Prefix
              (Tape_New, New_Len,
               Open_Stack (Depth).Start_Tape + 1, GStack (Depth).Done_End, New_Len,
               No_Link, GStack (Depth).Done_Key);
            GStack (Depth).Done_End := New_Len;
            GStack (Depth).Done_Key := GStack (Depth).Cur_Key;
            GStack (Depth).Has_Key  := False;
         end if;
      end if;
   end Lemma_After_Append_Primitive;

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
   is
      pragma Unreferenced (CKind, Root_First);
      New_Len   : constant Tape_Count  := Old_Len + 1;
      New_Depth : constant Depth_Range := Old_Depth + 1;
   begin
      pragma Assert (Tape_Initialized (Tape_New, New_Len));
      pragma Assert (Valid_Key_Links (Input, Tape_New, New_Len));
      Lemma_Preserve_Closed_Structures (Tape_Old, Tape_New, Old_Len, New_Len, No_Link);
      Lemma_Preserve_Inter_Token_Gaps (Input, Tape_Old, Tape_New, Old_Len, New_Len);
      if Old_Len >= 1 then
         pragma Assert
           (Token_First_Byte (Tape_New (Old_Len - 1)) < Token_First_Byte (Tape_New (Old_Len))
            and then Token_Gap_Start (Tape_New (Old_Len - 1)) <=
                       Token_First_Byte (Tape_New (Old_Len))
            and then Valid_Inter_Token_Gap (Input, Tape_New (Old_Len - 1), Tape_New (Old_Len)));
      end if;
      pragma Assert
        (for all I in 0 .. New_Len - 2 =>
           Token_First_Byte (Tape_New (I)) < Token_First_Byte (Tape_New (I + 1))
           and then Token_Gap_Start (Tape_New (I)) <= Token_First_Byte (Tape_New (I + 1))
           and then Valid_Inter_Token_Gap (Input, Tape_New (I), Tape_New (I + 1)));
      Preserve_Stack_Frames
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Open_Old, Key_Old, GStack, Old_Depth, Check_Dup, No_Link);
      if Check_Dup then
         Lemma_All_Keys_Frame (Input, Tape_Old, Tape_New, Old_Len, New_Len);
         pragma Assert (All_Keys_Unique_In_Objects (Input, Tape_New, New_Len));
      end if;

      Lemma_Empty_Structures (Input, Tape_New, New_Len, New_Len, Bloom.Empty);

      GStack (New_Depth) :=
        (Done_End => New_Len,
         Done_Key => No_Link,
         Has_Key  => False,
         Cur_Key  => 0);

      pragma Assert
        (for all I in 0 .. Old_Len - 1 =>
           Is_On_Stack (Open_New, New_Depth, I) = Is_On_Stack (Open_Old, Old_Depth, I));
      pragma Assert (Is_On_Stack (Open_New, New_Depth, Old_Len));
      pragma Assert (Token_Content_Valid (Input, Tape_New (Old_Len), Closed => False));

      Lemma_Append_Preserves_Partial_Tape
        (Input, Tape_Old, Tape_New, Old_Len, Byte_Pos, Byte_Pos + 1,
         Open_Old, Open_New, Old_Depth, New_Depth, Check_Dup);

      for D in 1 .. New_Depth loop
         if D <= Old_Depth then
            pragma Assert (Open_New (D) = Open_Old (D));
            pragma Assert (Open_Old (D).Start_Byte < Byte_Pos);
            pragma Assert (Token_First_Byte (Tape_New (Old_Len)) = Byte_Pos);
            pragma Assert (Tape_New (Old_Len).Link = No_Link);
         else
            pragma Assert (Open_New (D).Start_Tape = Old_Len);
         end if;
         pragma Assert
           (for all J in Open_New (D).Start_Tape + 1 .. New_Len - 1 =>
              Token_First_Byte (Tape_New (J)) > Open_New (D).Start_Byte
              and then
                (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                       | Tok_Object_Start | Tok_Object_End
                   and then Tape_New (J).Link /= No_Link
                 then
                   Tape_New (J).Link > Open_New (D).Start_Tape
                   and then Tape_New (J).Link < New_Len));
         pragma Loop_Invariant
           (for all K in 1 .. D =>
              Open_New (K).Start_Tape < New_Len
              and then Open_New (K).Start_Byte < Byte_Pos + 1
              and then Tape_New (Open_New (K).Start_Tape).Kind =
                         (if Open_New (K).Kind = Container_Array then Tok_Array_Start
                          else Tok_Object_Start)
              and then Tape_New (Open_New (K).Start_Tape).Link = No_Link
              and then Tape_New (Open_New (K).Start_Tape).Start_Pos = Open_New (K).Start_Byte
              and then
                (Key_New (K).Last_Key_Idx = No_Link
                 or else
                   (Key_New (K).Last_Key_Idx < New_Len
                    and then Tape_New (Key_New (K).Last_Key_Idx).Kind = Tok_Key))
              and then
                (if Check_Dup then
                   Bloom_Covers_Chain
                     (Input, Tape_New, New_Len,
                      Key_New (K).Last_Key_Idx,
                      Key_New (K).Key_Bloom))
              and then GStack (K).Done_End >= Open_New (K).Start_Tape + 1
              and then GStack (K).Done_End <= New_Len
              and then
                (if Open_New (K).Kind = Container_Array then
                   not GStack (K).Has_Key
                   and then Valid_Array_Structure
                              (Tape_New, New_Len,
                               Open_New (K).Start_Tape + 1, GStack (K).Done_End)
                 else
                   Valid_Object_Prefix
                     (Tape_New, New_Len,
                      Open_New (K).Start_Tape + 1, GStack (K).Done_End,
                      No_Link, GStack (K).Done_Key)
                   and then
                     (if GStack (K).Has_Key then
                        GStack (K).Cur_Key = GStack (K).Done_End
                        and then GStack (K).Cur_Key < New_Len
                        and then Tape_New (GStack (K).Cur_Key).Kind = Tok_Key
                        and then Tape_New (GStack (K).Cur_Key).Link = GStack (K).Done_Key
                        and then Key_New (K).Last_Key_Idx = GStack (K).Cur_Key
                      else
                        Key_New (K).Last_Key_Idx = GStack (K).Done_Key)));
         pragma Loop_Invariant
           (for all K in 1 .. D =>
              (for all J in Open_New (K).Start_Tape + 1 .. New_Len - 1 =>
                 Token_First_Byte (Tape_New (J)) > Open_New (K).Start_Byte
                 and then
                   (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                          | Tok_Object_Start | Tok_Object_End
                      and then Tape_New (J).Link /= No_Link
                    then
                      Tape_New (J).Link > Open_New (K).Start_Tape
                      and then Tape_New (J).Link < New_Len)));
      end loop;
      pragma Assert
        (for all D in 1 .. New_Depth - 1 =>
           Open_New (D).Start_Tape < Open_New (D + 1).Start_Tape
           and then
             (if Open_New (D).Kind = Container_Array then
                GStack (D).Done_End = Open_New (D + 1).Start_Tape
              else
                GStack (D).Has_Key
                and then GStack (D).Cur_Key + 1 = Open_New (D + 1).Start_Tape));
      pragma Assert
        (for all D1 in 1 .. New_Depth =>
           (for all D2 in D1 + 1 .. New_Depth =>
              Open_New (D1).Start_Tape < Open_New (D2).Start_Tape));
      pragma Assert (Open_New (1).Start_Tape = 0);
      pragma Assert
        (Stack_Valid
           (Input, Tape_New, New_Len, Byte_Pos + 1,
            Open_New, Key_New, GStack, New_Depth, Check_Dup));
   end Lemma_After_Open_Container;

   procedure Close_Self_Structure
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Open_Idx   : Tape_Index;
      CKind      : Container_Kind;
      Done_K     : Link_Index)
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
                               and then Open_Idx < Old_Len
                               and then Valid_Key_Links (Input, Tape_Old, Old_Len)
                               and then Valid_Key_Links (Input, Tape_New, Old_Len + 1)
                               and then
                                 (for all K in Open_Idx + 1 .. Old_Len - 1 =>
                                    Tape_New (K) = Tape_Old (K))
                               and then
                                 (if CKind = Container_Array then
                                    Valid_Array_Structure
                                      (Tape_Old, Old_Len, Open_Idx + 1, Old_Len)
                                  else
                                    (Done_K = No_Link
                                     or else
                                       (Done_K < Old_Len
                                        and then Tape_Old (Done_K).Kind = Tok_Key))
                                    and then Valid_Object_Prefix
                                               (Tape_Old, Old_Len,
                                                Open_Idx + 1, Old_Len, No_Link, Done_K)),
     Post                   =>
       (if CKind = Container_Array then
          Valid_Array_Structure (Tape_New, Old_Len + 1, Open_Idx + 1, Old_Len)
        else
          Valid_Object_Structure (Tape_New, Old_Len + 1, Open_Idx + 1, Old_Len, No_Link))
   is
      pragma Unreferenced (Input);
      New_Len : constant Tape_Count := Old_Len + 1;
   begin
      if CKind = Container_Array then
         Lemma_Array_Structure_Frame
           (Tape_Old, Tape_New, Old_Len, New_Len, Open_Idx + 1, Old_Len);
      else
         Lemma_Object_Prefix_Frame
           (Tape_Old, Tape_New, Old_Len, New_Len, Open_Idx + 1, Old_Len, No_Link, Done_K);
         Lemma_Prefix_To_Object_Structure
           (Tape_New, New_Len, Open_Idx + 1, Old_Len, No_Link, Done_K);
      end if;
   end Close_Self_Structure;

   procedure Extend_Parent_Frame
     (Input      : Byte_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Open_Idx   : Tape_Index;
      Open_Stack : Open_Stack_Array;
      GStack     : in out Ghost_Stack_Array;
      New_Depth  : Depth_Range)
   with
     Ghost,
     Relaxed_Initialization => Tape_New,
     Global                 => null,
     Always_Terminates,
     Pre                    => Valid_Input (Input)
                               and then Tape_New'First = 0
                               and then Tape_New'Length <= Max_Tape_Size
                               and then Old_Len < Tape_New'Length
                               and then New_Depth >= 1
                               and then Open_Idx < Old_Len
                               and then Open_Stack (New_Depth).Start_Tape < Open_Idx
                               and then GStack (New_Depth).Done_End >=
                                          Open_Stack (New_Depth).Start_Tape + 1
                               and then Valid_Key_Links (Input, Tape_New, Old_Len + 1)
                               and then Tape_New (Open_Idx).Kind in
                                          Tok_Array_Start | Tok_Object_Start
                               and then Tape_New (Open_Idx).Link = Old_Len
                               and then
                                 (if Open_Stack (New_Depth).Kind = Container_Array then
                                    not GStack (New_Depth).Has_Key
                                    and then GStack (New_Depth).Done_End = Open_Idx
                                    and then Valid_Array_Structure
                                               (Tape_New, Old_Len + 1,
                                                Open_Stack (New_Depth).Start_Tape + 1, Open_Idx)
                                  else
                                    GStack (New_Depth).Has_Key
                                    and then GStack (New_Depth).Cur_Key = GStack (New_Depth).Done_End
                                    and then GStack (New_Depth).Cur_Key + 1 = Open_Idx
                                    and then Tape_New (GStack (New_Depth).Cur_Key).Kind = Tok_Key
                                    and then Tape_New (GStack (New_Depth).Cur_Key).Link =
                                               GStack (New_Depth).Done_Key
                                    and then Valid_Object_Prefix
                                               (Tape_New, Old_Len + 1,
                                                Open_Stack (New_Depth).Start_Tape + 1,
                                                GStack (New_Depth).Done_End,
                                                No_Link, GStack (New_Depth).Done_Key)),
     Post                   => (for all D in 1 .. New_Depth - 1 =>
                                  GStack (D) = GStack'Old (D))
                               and then GStack (New_Depth).Done_End = Old_Len + 1
                               and then not GStack (New_Depth).Has_Key
                               and then
                                 (if Open_Stack (New_Depth).Kind = Container_Array then
                                    Valid_Array_Structure
                                      (Tape_New, Old_Len + 1,
                                       Open_Stack (New_Depth).Start_Tape + 1, Old_Len + 1)
                                  else
                                    GStack (New_Depth).Done_Key = GStack'Old (New_Depth).Cur_Key
                                    and then Valid_Object_Prefix
                                               (Tape_New, Old_Len + 1,
                                                Open_Stack (New_Depth).Start_Tape + 1,
                                                Old_Len + 1,
                                                No_Link, GStack (New_Depth).Done_Key))
   is
      pragma Unreferenced (Input);
      New_Len : constant Tape_Count := Old_Len + 1;
   begin
      if Open_Stack (New_Depth).Kind = Container_Array then
         Lemma_Extend_Array_Structure
           (Tape_New, New_Len, Open_Stack (New_Depth).Start_Tape + 1, Open_Idx, New_Len);
         GStack (New_Depth).Done_End := New_Len;
      else
         Lemma_Extend_Object_Prefix
           (Tape_New, New_Len,
            Open_Stack (New_Depth).Start_Tape + 1, GStack (New_Depth).Done_End, New_Len,
            No_Link, GStack (New_Depth).Done_Key);
         GStack (New_Depth).Done_End := New_Len;
         GStack (New_Depth).Done_Key := GStack (New_Depth).Cur_Key;
         GStack (New_Depth).Has_Key  := False;
      end if;
   end Extend_Parent_Frame;

   procedure Lemma_Close_Preserves_Stack_Valid
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Close_Byte : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Key_Stack  : Key_Stack_Array;
      GStack_Old : Ghost_Stack_Array;
      GStack_New : Ghost_Stack_Array;
      Old_Depth  : Depth_Range;
      Check_Dup  : Boolean)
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
                               and then Open_Stack (Old_Depth).Start_Tape < Old_Len
                               and then Open_Stack (Old_Depth).Start_Byte < Close_Byte
                               and then Stack_Valid
                                          (Input, Tape_Old, Old_Len, Close_Byte,
                                           Open_Stack, Key_Stack, GStack_Old, Old_Depth, Check_Dup)
                               and then Valid_Key_Links (Input, Tape_New, Old_Len + 1)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if K /= Open_Stack (Old_Depth).Start_Tape then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 Tape_New (Open_Stack (Old_Depth).Start_Tape) =
                                   (Tape_Old (Open_Stack (Old_Depth).Start_Tape) with delta
                                      Length => (Close_Byte - Open_Stack (Old_Depth).Start_Byte) + 1,
                                      Link   => Old_Len)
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
                               and then Token_In_Bounds (Input, Tape_New (Old_Len - 1))
                               and then Token_First_Byte (Tape_New (Old_Len - 1)) < Close_Byte
                               and then Token_Gap_Start (Tape_New (Old_Len - 1)) <= Close_Byte
                               and then Valid_Inter_Token_Gap
                                          (Input, Tape_New (Old_Len - 1), Tape_New (Old_Len))
                               and then
                                 (for all I in 0 .. Old_Len - 2 =>
                                    Token_First_Byte (Tape_New (I)) <
                                      Token_First_Byte (Tape_New (I + 1))
                                    and then Token_Gap_Start (Tape_New (I)) <=
                                      Token_First_Byte (Tape_New (I + 1))
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_New (I), Tape_New (I + 1)))
                               and then
                                 (for all D in 1 .. Old_Depth - 1 =>
                                    (if Check_Dup then
                                       Bloom_Covers_Chain
                                         (Input, Tape_New, Old_Len + 1,
                                          Key_Stack (D).Last_Key_Idx,
                                          Key_Stack (D).Key_Bloom)))
                               and then
                                 (for all D in 1 .. Old_Depth - 2 =>
                                    GStack_New (D) = GStack_Old (D)
                                    and then
                                      (if Open_Stack (D).Kind = Container_Array then
                                         Valid_Array_Structure
                                           (Tape_New, Old_Len + 1,
                                            Open_Stack (D).Start_Tape + 1, GStack_New (D).Done_End)
                                       else
                                         Valid_Object_Prefix
                                           (Tape_New, Old_Len + 1,
                                            Open_Stack (D).Start_Tape + 1, GStack_New (D).Done_End,
                                            No_Link, GStack_New (D).Done_Key)))
                               and then
                                 (if Old_Depth >= 2 then
                                    GStack_New (Old_Depth - 1).Done_End = Old_Len + 1
                                    and then not GStack_New (Old_Depth - 1).Has_Key
                                    and then
                                      (if Open_Stack (Old_Depth - 1).Kind = Container_Array then
                                         Valid_Array_Structure
                                           (Tape_New, Old_Len + 1,
                                            Open_Stack (Old_Depth - 1).Start_Tape + 1, Old_Len + 1)
                                       else
                                         GStack_New (Old_Depth - 1).Done_Key =
                                           GStack_Old (Old_Depth - 1).Cur_Key
                                         and then Valid_Object_Prefix
                                                    (Tape_New, Old_Len + 1,
                                                     Open_Stack (Old_Depth - 1).Start_Tape + 1,
                                                     Old_Len + 1,
                                                     No_Link,
                                                     GStack_New (Old_Depth - 1).Done_Key))),
     Post                   => Stack_Valid
                                 (Input, Tape_New, Old_Len + 1, Close_Byte + 1,
                                  Open_Stack, Key_Stack, GStack_New, Old_Depth - 1, Check_Dup)
   is
      pragma Unreferenced (Input, Tape_Old, Tape_New, Old_Len, Close_Byte,
                           Open_Stack, Key_Stack, GStack_Old, GStack_New,
                           Old_Depth, Check_Dup);
   begin
      null;
   end Lemma_Close_Preserves_Stack_Valid;

   procedure Lemma_Close_Preserves_Partial_Tape
     (Input      : Byte_Array;
      Tape_Old   : Tape_Array;
      Tape_New   : Tape_Array;
      Old_Len    : Tape_Count;
      Close_Byte : Byte_Index;
      Open_Stack : Open_Stack_Array;
      Old_Depth  : Depth_Range;
      Check_Dup  : Boolean)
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
                               and then Open_Stack (Old_Depth).Start_Tape < Old_Len
                               and then Open_Stack (Old_Depth).Start_Byte < Close_Byte
                               and then
                                 (if Open_Stack (Old_Depth).Kind = Container_Array then
                                    Input (Close_Byte) = 16#5D#
                                  else
                                    Input (Close_Byte) = 16#7D#)
                               and then Partial_Tape_Valid
                                          (Input, Tape_Old, Old_Len, Close_Byte,
                                           Open_Stack, Old_Depth, Check_Dup)
                               and then Tape_Old (Open_Stack (Old_Depth).Start_Tape).Kind =
                                          (if Open_Stack (Old_Depth).Kind = Container_Array then
                                             Tok_Array_Start
                                           else
                                             Tok_Object_Start)
                               and then Tape_Old (Open_Stack (Old_Depth).Start_Tape).Start_Pos =
                                          Open_Stack (Old_Depth).Start_Byte
                               and then Valid_Key_Links (Input, Tape_New, Old_Len + 1)
                               and then
                                 (for all K in 0 .. Old_Len - 1 =>
                                    (if K /= Open_Stack (Old_Depth).Start_Tape then
                                       Tape_New (K) = Tape_Old (K)))
                               and then
                                 Tape_New (Open_Stack (Old_Depth).Start_Tape) =
                                   (Tape_Old (Open_Stack (Old_Depth).Start_Tape) with delta
                                      Length => (Close_Byte - Open_Stack (Old_Depth).Start_Byte) + 1,
                                      Link   => Old_Len)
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
                               and then Token_In_Bounds (Input, Tape_New (Old_Len - 1))
                               and then Token_First_Byte (Tape_New (Old_Len - 1)) < Close_Byte
                               and then Token_Gap_Start (Tape_New (Old_Len - 1)) <= Close_Byte
                               and then Valid_Inter_Token_Gap
                                          (Input, Tape_New (Old_Len - 1), Tape_New (Old_Len))
                               and then
                                 (for all I in 0 .. Old_Len - 2 =>
                                    Token_First_Byte (Tape_New (I)) <
                                      Token_First_Byte (Tape_New (I + 1))
                                    and then Token_Gap_Start (Tape_New (I)) <=
                                      Token_First_Byte (Tape_New (I + 1))
                                    and then Valid_Inter_Token_Gap
                                               (Input, Tape_New (I), Tape_New (I + 1)))
                               and then not Is_On_Stack
                                              (Open_Stack, Old_Depth - 1,
                                               Open_Stack (Old_Depth).Start_Tape)
                               and then
                                 (for all I in 0 .. Old_Len - 1 =>
                                    (if I /= Open_Stack (Old_Depth).Start_Tape then
                                       Is_On_Stack (Open_Stack, Old_Depth - 1, I) =
                                         Is_On_Stack (Open_Stack, Old_Depth, I)))
                               and then
                                 (for all J in Open_Stack (Old_Depth).Start_Tape + 1 .. Old_Len - 1
                                  =>
                                    Token_First_Byte (Tape_New (J)) >
                                      Open_Stack (Old_Depth).Start_Byte
                                    and then Token_Last_Byte (Tape_New (J)) < Close_Byte
                                    and then
                                      (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                                             | Tok_Object_Start | Tok_Object_End
                                       then
                                         Tape_New (J).Link /= No_Link
                                         and then Tape_New (J).Link >
                                                    Open_Stack (Old_Depth).Start_Tape
                                         and then Tape_New (J).Link < Old_Len))
                               and then
                                 (if Open_Stack (Old_Depth).Kind = Container_Array then
                                    Valid_Array_Structure
                                      (Tape_New, Old_Len + 1,
                                       Open_Stack (Old_Depth).Start_Tape + 1, Old_Len)
                                  else
                                    Valid_Object_Structure
                                      (Tape_New, Old_Len + 1,
                                       Open_Stack (Old_Depth).Start_Tape + 1, Old_Len, No_Link))
                               and then
                                 (for all I in 0 .. Old_Len - 1 =>
                                    (if I /= Open_Stack (Old_Depth).Start_Tape
                                       and then Tape_Old (I).Kind = Tok_Array_Start
                                       and then Tape_Old (I).Link /= No_Link
                                     then
                                       Valid_Array_Structure
                                         (Tape_New, Old_Len + 1, I + 1, Tape_New (I).Link)
                                     elsif I /= Open_Stack (Old_Depth).Start_Tape
                                       and then Tape_Old (I).Kind = Tok_Object_Start
                                       and then Tape_Old (I).Link /= No_Link
                                     then
                                       Valid_Object_Structure
                                         (Tape_New, Old_Len + 1, I + 1, Tape_New (I).Link, No_Link)))
                               and then
                                 (if Check_Dup then
                                    All_Keys_Unique_In_Objects (Input, Tape_New, Old_Len + 1)),
     Post                   => Partial_Tape_Valid
                                 (Input, Tape_New, Old_Len + 1, Close_Byte + 1,
                                  Open_Stack, Old_Depth - 1, Check_Dup)
   is
      pragma Unreferenced (Check_Dup);
      Open_Idx : constant Tape_Index := Open_Stack (Old_Depth).Start_Tape;
   begin
      pragma Assert
        (Token_Content_Valid (Input, Tape_New (Open_Idx), Closed => True));
      pragma Assert
        (Token_Content_Valid (Input, Tape_New (Old_Len), Closed => True));
      pragma Assert
        (for all I in 0 .. Old_Len - 1 =>
           Token_First_Byte (Tape_New (I)) < Token_First_Byte (Tape_New (I + 1))
           and then Token_Gap_Start (Tape_New (I)) <= Token_First_Byte (Tape_New (I + 1))
           and then Valid_Inter_Token_Gap (Input, Tape_New (I), Tape_New (I + 1)));
   end Lemma_Close_Preserves_Partial_Tape;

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
   is
      pragma Unreferenced (Root_First);
      GStack_Snap : constant Ghost_Stack_Array := GStack;
      New_Len     : constant Tape_Count        := Old_Len + 1;
      New_Depth   : constant Depth_Range       := Old_Depth - 1;
      Open_Idx    : constant Tape_Index        := Open_Stack (Old_Depth).Start_Tape;
      CKind       : constant Container_Kind    := Open_Stack (Old_Depth).Kind;
      Done_K      : constant Link_Index        := GStack (Old_Depth).Done_Key;
   begin
      pragma Assert
        (for all D in 1 .. New_Depth => Open_Stack (D).Start_Tape /= Open_Idx);
      pragma Assert (not Is_On_Stack (Open_Stack, New_Depth, Open_Idx));
      pragma Assert
        (for all I in 0 .. Old_Len - 1 =>
           (if I /= Open_Idx then
              Is_On_Stack (Open_Stack, New_Depth, I) =
                Is_On_Stack (Open_Stack, Old_Depth, I)));
      pragma Assert
        (for all J in Open_Idx + 1 .. Old_Len - 1 =>
           not Is_On_Stack (Open_Stack, Old_Depth, J));
      pragma Assert (Valid_Key_Links (Input, Tape_New, New_Len));
      pragma Assert
        (for all J in Open_Idx + 1 .. Old_Len - 1 =>
           Token_First_Byte (Tape_New (J)) > Tape_New (Open_Idx).Start_Pos
           and then Token_Last_Byte (Tape_New (J)) < Close_Byte
           and then
             (if Tape_New (J).Kind in Tok_Array_Start | Tok_Array_End
                                    | Tok_Object_Start | Tok_Object_End
              then
                Tape_New (J).Link /= No_Link
                and then Tape_New (J).Link > Open_Idx
                and then Tape_New (J).Link < Old_Len));

      Lemma_Preserve_Closed_Structures (Tape_Old, Tape_New, Old_Len, New_Len, Open_Idx);
      Lemma_Preserve_Inter_Token_Gaps (Input, Tape_Old, Tape_New, Old_Len, New_Len);
      Lemma_Inter_Token_Gap_Same_Spans
        (Input,
         Tape_Old (Old_Len - 1), Tape_New (Old_Len),
         Tape_New (Old_Len - 1), Tape_New (Old_Len));
      Preserve_Stack_Frames
        (Input, Tape_Old, Tape_New, Old_Len, New_Len,
         Open_Stack, Key_Stack, GStack, New_Depth, Check_Dup, Open_Idx);

      Close_Self_Structure (Input, Tape_Old, Tape_New, Old_Len, Open_Idx, CKind, Done_K);

      if Check_Dup then
         Lemma_All_Keys_Frame (Input, Tape_Old, Tape_New, Old_Len, New_Len);
      end if;

      if New_Depth >= 1 then
         Extend_Parent_Frame
           (Input, Tape_New, Old_Len, Open_Idx, Open_Stack, GStack, New_Depth);
      else
         pragma Assert (Open_Idx = 0);
         pragma Assert (Root_Closed (Tape_New, New_Len));
         pragma Assert (Root_End_Matches (Input, Tape_New, New_Len, Close_Byte));
      end if;

      Lemma_Close_Preserves_Stack_Valid
        (Input, Tape_Old, Tape_New, Old_Len, Close_Byte,
         Open_Stack, Key_Stack, GStack_Snap, GStack, Old_Depth, Check_Dup);
      Lemma_Close_Preserves_Partial_Tape
        (Input, Tape_Old, Tape_New, Old_Len, Close_Byte,
         Open_Stack, Old_Depth, Check_Dup);
   end Lemma_After_Close_Container;

   procedure Lemma_Finalize_Closed_Tape
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Parsed_End : Byte_Count;
      Open_Stack : Open_Stack_Array;
      Check_Dup  : Boolean;
      Root_First : Byte_Index;
      Root_Last  : Byte_Index)
   is
      pragma Unreferenced (Check_Dup, Root_First, Root_Last);
   begin
      pragma Assert
        (for all I in 0 .. Tape_Len - 1 => not Is_On_Stack (Open_Stack, 0, I));
      pragma Assert (Valid_Closed_Container_Links (Tape, Tape_Len));
      pragma Assert (Monotonic_And_Contained (Input, Tape, Tape_Len, Parsed_End));
      pragma Assert (Valid_Inter_Token_Bytes (Input, Tape, Tape_Len));
   end Lemma_Finalize_Closed_Tape;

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
   is
      pragma Unreferenced (Input, Tape, Tape_Len, Pos, Open_Stack, Key_Stack,
                           GStack, Depth, Check_Dup);
   begin
      null;
   end Lemma_Extract_Stack_Facts;

end Spark_Json.Parser_State;
