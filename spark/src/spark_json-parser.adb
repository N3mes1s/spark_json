pragma SPARK_Mode (On);

with Spark_Json.Bloom;
with Spark_Json.Completeness_Model;
with Spark_Json.Numbers;
with Spark_Json.Parser_State;
with Spark_Json.Strings;

package body Spark_Json.Parser is

   use Completeness_Model;
   use Grammar_Spec;
   use Parser_State;
   use Proof_Model;

   type Parse_State is
     (Expect_Value,
      Expect_Array_First,
      Expect_Object_First,
      Expect_Object_Key,
      Expect_After_Value);

   function To_Mode (S : Parse_State) return Spec_Mode is
     (case S is
        when Expect_Value        => Mode_Value,
        when Expect_Array_First  => Mode_Array_First,
        when Expect_Object_First => Mode_Object_First,
        when Expect_Object_Key   => Mode_Object_Key,
        when Expect_After_Value  => Mode_After_Value)
   with Ghost;

   procedure Skip_Whitespace
     (Input : Byte_Array;
      Pos   : in out Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input) and then Pos <= Input'Length,
     Post   => Pos >= Pos'Old
               and then Pos <= Input'Length
               and then All_Whitespace (Input, Pos'Old, Pos)
               and then (Pos = Input'Length or else not Is_Whitespace (Input (Pos)))
   is
      Start_P : constant Byte_Count := Pos;
   begin
      while Pos < Input'Length and then Is_Whitespace (Input (Pos)) loop
         pragma Loop_Invariant (Pos >= Start_P and then Pos < Input'Length);
         pragma Loop_Invariant (All_Whitespace (Input, Start_P, Pos));
         pragma Loop_Variant (Increases => Pos);
         Pos := Pos + 1;
      end loop;
   end Skip_Whitespace;

   procedure Scan_Literal
     (Input    : Byte_Array;
      Pos      : Byte_Count;
      Kind     : out Token_Kind;
      Len      : out Byte_Count;
      Next_Pos : out Byte_Count;
      Status   : out Status_Code)
   with
     Global => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Pos < Input'Length
               and then Input (Pos) in 16#66# | 16#6E# | 16#74#,
     Post   =>
       (if Status = Status_Ok then
          Next_Pos = Pos + Len
          and then Next_Pos <= Input'Length
          and then
            ((Kind = Tok_True and then Len = 4 and then Is_True_Bytes (Input, Pos))
             or else
             (Kind = Tok_False and then Len = 5 and then Is_False_Bytes (Input, Pos))
             or else
             (Kind = Tok_Null and then Len = 4 and then Is_Null_Bytes (Input, Pos)))
        else
          Status = Err_Invalid_Literal)
       and then
         (if (Input (Pos) = 16#74# and then Is_True_Bytes (Input, Pos))
             or else (Input (Pos) = 16#66# and then Is_False_Bytes (Input, Pos))
             or else (Input (Pos) = 16#6E# and then Is_Null_Bytes (Input, Pos))
          then
             Status = Status_Ok)
   is
      B : constant Byte := Input (Pos);
   begin
      Kind     := Tok_Null;
      Len      := 0;
      Next_Pos := Pos;

      if B = 16#74# then
         if Is_True_Bytes (Input, Pos) then
            Kind     := Tok_True;
            Len      := 4;
            Next_Pos := Pos + 4;
            Status   := Status_Ok;
         else
            Status := Err_Invalid_Literal;
         end if;
      elsif B = 16#66# then
         if Is_False_Bytes (Input, Pos) then
            Kind     := Tok_False;
            Len      := 5;
            Next_Pos := Pos + 5;
            Status   := Status_Ok;
         else
            Status := Err_Invalid_Literal;
         end if;
      else
         if Is_Null_Bytes (Input, Pos) then
            Kind     := Tok_Null;
            Len      := 4;
            Next_Pos := Pos + 4;
            Status   := Status_Ok;
         else
            Status := Err_Invalid_Literal;
         end if;
      end if;
   end Scan_Literal;

   procedure Parse
     (Input   : Byte_Array;
      Tape    : out Tape_Array;
      Options : Parse_Options;
      Result  : out Parse_Result)
   is
      Limit      : constant Byte_Count := Input'Length;
      Tape_Cap   : constant Tape_Count := Tape'Length;
      Check_Dup  : constant Boolean    := Options.Reject_Duplicate_Keys;
      Doc_Spec   : constant Spec_Result :=
        Spec_Parse_Document (Input, Options.Max_Depth, Check_Dup) with Ghost;
      Doc_Valid  : constant Boolean     := Doc_Spec.Valid with Ghost;
      Doc_End    : constant Byte_Count  :=
        (if Doc_Valid then Doc_Spec.End_Pos else 0) with Ghost;
      Doc_Toks   : constant Byte_Count  :=
        (if Doc_Valid then Doc_Spec.Tokens else 0) with Ghost;
      Pos        : Byte_Count          := 0;
      Tape_Len   : Tape_Count          := 0;
      Open_Stack : Open_Stack_Array    := [others => (Container_Array, 0, 0)];
      Key_Stack  : Key_Stack_Array     := [others => (No_Link, Bloom.Empty)];
      GStack     : Ghost_Stack_Array   := [others => (0, No_Link, False, 0)] with Ghost;
      Spec_Stack : Spec_Stack_Array    := [others => (0, 0, 0, 0, 0, 0, 0)] with Ghost;
      Depth      : Depth_Range         := 0;
      State      : Parse_State         := Expect_Value;
      Root_First : Byte_Index          := 0 with Ghost;
      Root_Last  : Byte_Index          := 0 with Ghost;
      Last_End   : Byte_Count          := 0 with Ghost;
      Sep_Pos    : Byte_Index          := 0 with Ghost;

      procedure Fail (St : Status_Code; Err_P : Byte_Count)
      with
        Always_Terminates,
        Pre  => St /= Status_Ok
                and then Tape_Len <= Tape_Cap
                and then Err_P <= Limit,
        Post => Result.Status = St
                and then Result.Tape_Len = Tape_Len
                and then Result.Error_Pos = Err_P
                and then Result.Parsed_End = 0
      is
      begin
         Result :=
           (Status     => St,
            Tape_Len   => Tape_Len,
            Error_Pos  => Err_P,
            Parsed_End => 0);
      end Fail;

      function State_Inv return Boolean is
        (Pos <= Limit
         and then Tape_Len <= Tape_Cap
         and then Depth <= Options.Max_Depth
         and then Tape_Initialized (Tape, Tape_Len)
         and then
           (if Tape_Len = 0 then
              Depth = 0
              and then State = Expect_Value
              and then All_Whitespace (Input, 0, Pos)
            else
              Root_First < Limit
              and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
              and then All_Whitespace (Input, 0, Root_First))
         and then
           (if State = Expect_Array_First then
              Depth >= 1
              and then Open_Stack (Depth).Kind = Container_Array
              and then GStack (Depth).Done_End = Tape_Len
              and then not GStack (Depth).Has_Key)
         and then
           (if State in Expect_Object_First | Expect_Object_Key then
              Depth >= 1
              and then Open_Stack (Depth).Kind = Container_Object
              and then GStack (Depth).Done_End = Tape_Len
              and then not GStack (Depth).Has_Key)
         and then
           (if State = Expect_Value and then Depth >= 1 then
              (if Open_Stack (Depth).Kind = Container_Array then
                 GStack (Depth).Done_End = Tape_Len
               else
                 GStack (Depth).Has_Key
                 and then GStack (Depth).Cur_Key + 1 = Tape_Len))
         and then
           (if State = Expect_Value and then Depth = 0 then Tape_Len = 0)
         and then
           (if State = Expect_After_Value then
              Tape_Len >= 1
              and then
                (if Depth = 0 then
                   Root_Closed (Tape, Tape_Len)
                   and then Root_End_Matches (Input, Tape, Tape_Len, Root_Last)
                   and then Root_Last + 1 = Pos
                 else
                   GStack (Depth).Done_End = Tape_Len
                   and then not GStack (Depth).Has_Key))
         and then
           (if Depth >= 1 then Tape_Len >= 1)
         and then
           (if Tape_Len >= 1 then
              Token_In_Bounds (Input, Tape (Tape_Len - 1))
              and then Last_End = Token_Gap_Start (Tape (Tape_Len - 1))
              and then Last_End <= Pos
              and then
                (if State = Expect_Array_First then
                   Tape (Tape_Len - 1).Kind = Tok_Array_Start
                   and then All_Whitespace (Input, Last_End, Pos)
                 elsif State = Expect_Object_First then
                   Tape (Tape_Len - 1).Kind = Tok_Object_Start
                   and then All_Whitespace (Input, Last_End, Pos)
                 elsif State = Expect_After_Value then
                   Tape (Tape_Len - 1).Kind not in
                     Tok_Array_Start | Tok_Object_Start | Tok_Key
                   and then All_Whitespace (Input, Last_End, Pos)
                 elsif State = Expect_Object_Key
                    or else (State = Expect_Value
                             and then Depth >= 1
                             and then Open_Stack (Depth).Kind = Container_Array)
                 then
                   Tape (Tape_Len - 1).Kind not in
                     Tok_Array_Start | Tok_Object_Start | Tok_Key
                   and then Last_End <= Sep_Pos
                   and then Sep_Pos < Pos
                   and then Input (Sep_Pos) = 16#2C#
                   and then All_Whitespace (Input, Last_End, Sep_Pos)
                   and then All_Whitespace (Input, Sep_Pos + 1, Pos)
                 elsif State = Expect_Value
                   and then Depth >= 1
                   and then Open_Stack (Depth).Kind = Container_Object
                 then
                   Tape (Tape_Len - 1).Kind = Tok_Key
                   and then Last_End <= Sep_Pos
                   and then Sep_Pos < Pos
                   and then Input (Sep_Pos) = 16#3A#
                   and then All_Whitespace (Input, Last_End, Sep_Pos)
                   and then All_Whitespace (Input, Sep_Pos + 1, Pos))))
      with
        Ghost,
        Pre => Valid_Input (Input)
               and then Limit = Input'Length
               and then Tape'First = 0
               and then Tape'Length <= Max_Tape_Size
               and then Tape_Cap = Tape'Length;

      function Complete_Inv return Boolean is
        (Complete_Valid
           (Input, Tape, Tape_Len, Pos, Open_Stack, Key_Stack, Spec_Stack,
            Depth, To_Mode (State), Options.Max_Depth, Check_Dup,
            Doc_Valid, Doc_End, Doc_Toks))
      with
        Ghost,
        Pre => Valid_Input (Input)
               and then Limit = Input'Length
               and then Tape'First = 0
               and then Tape'Length <= Max_Tape_Size
               and then Tape_Cap = Tape'Length
               and then Pos <= Limit
               and then Tape_Len <= Tape_Cap
               and then Depth <= Options.Max_Depth
               and then Doc_End <= Limit
               and then Doc_Toks <= Limit;

      function Make_Open_Entry
        (CKind    : Container_Kind;
         Byte_Pos : Byte_Index) return Tape_Entry
      is
        ((Kind      => (if CKind = Container_Array then Tok_Array_Start
                        else Tok_Object_Start),
          Flags     => Flag_None,
          Reserved  => 0,
          Start_Pos => Byte_Pos,
          Length    => 1,
          Link      => No_Link))
      with Ghost;

      procedure Do_Close_Container (Close_Byte : Byte_Index)
      with
        Always_Terminates,
        Pre  => Valid_Input (Input)
                and then Limit = Input'Length
                and then Tape'First = 0
                and then Tape'Length <= Max_Tape_Size
                and then Tape_Cap = Tape'Length
                and then Tape_Len < Tape_Cap
                and then Tape_Initialized (Tape, Tape_Len)
                and then Depth >= 1
                and then Close_Byte < Limit
                and then not GStack (Depth).Has_Key
                and then GStack (Depth).Done_End = Tape_Len
                and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
                and then
                  (if Open_Stack (Depth).Kind = Container_Array then
                     Input (Close_Byte) = 16#5D#
                   else
                     Input (Close_Byte) = 16#7D#)
                and then Tape_Len >= 1
                and then Token_In_Bounds (Input, Tape (Tape_Len - 1))
                and then Tape (Tape_Len - 1).Kind /= Tok_Key
                and then Token_Gap_Start (Tape (Tape_Len - 1)) <= Close_Byte
                and then All_Whitespace (Input, Token_Gap_Start (Tape (Tape_Len - 1)), Close_Byte)
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Close_Byte,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Close_Byte, Open_Stack, Depth, Check_Dup),
        Post => Tape_Len = Tape_Len'Old + 1
                and then Tape_Initialized (Tape, Tape_Len)
                and then Depth = Depth'Old - 1
                and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
                and then Token_In_Bounds (Input, Tape (Tape_Len - 1))
                and then Tape (Tape_Len - 1).Kind in Tok_Array_End | Tok_Object_End
                and then Token_Gap_Start (Tape (Tape_Len - 1)) = Close_Byte + 1
                and then
                  (if Depth = 0 then
                     Root_Closed (Tape, Tape_Len)
                     and then Root_End_Matches (Input, Tape, Tape_Len, Close_Byte)
                   else
                     GStack (Depth).Done_End = Tape_Len
                     and then not GStack (Depth).Has_Key)
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Close_Byte + 1,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Close_Byte + 1, Open_Stack, Depth, Check_Dup)
                and then Valid_Key_Links (Input, Tape, Tape_Len)
                and then (if Depth >= 1 then Open_Stack (Depth).Start_Byte < Close_Byte + 1)
                and then
                  (for all K in 0 .. Tape_Len'Old - 1 =>
                     (if Tape'Old (K).Kind = Tok_Key then Tape (K) = Tape'Old (K)))
      is
         Old_Len   : constant Tape_Count     := Tape_Len;
         Old_Depth : constant Depth_Range    := Depth;
         Tape_Old  : constant Tape_Array     := Tape with Ghost, Relaxed_Initialization;
         Open_Idx  : constant Tape_Index     := Open_Stack (Old_Depth).Start_Tape;
         Open_Byte : constant Byte_Index     := Open_Stack (Old_Depth).Start_Byte;
         End_Kind  : constant Token_Kind     :=
           (if Open_Stack (Old_Depth).Kind = Container_Array then Tok_Array_End
            else Tok_Object_End);
      begin
         Lemma_Extract_Top_Open_Frame
           (Input, Tape, Old_Len, Close_Byte, Open_Stack, Key_Stack, GStack, Old_Depth, Check_Dup);
         Lemma_Extract_Stack_Facts
           (Input, Tape, Old_Len, Close_Byte, Open_Stack, Key_Stack, GStack, Old_Depth, Check_Dup);

         Tape (Open_Idx).Length := (Close_Byte - Open_Byte) + 1;
         Tape (Open_Idx).Link   := Old_Len;

         Tape (Old_Len) :=
           (Kind      => End_Kind,
            Flags     => Flag_None,
            Reserved  => 0,
            Start_Pos => Close_Byte,
            Length    => 1,
            Link      => Open_Idx);
         Tape_Len := Old_Len + 1;
         Depth    := Old_Depth - 1;

         Lemma_Inter_Token_Gap_Ws (Input, Tape_Old (Old_Len - 1), Tape (Old_Len));
         Lemma_After_Close_Container
           (Input, Tape_Old, Tape, Old_Len, Close_Byte,
            Open_Stack, Key_Stack, GStack, Old_Depth, Check_Dup, Root_First);
         Lemma_Extract_Stack_Facts
           (Input, Tape, Tape_Len, Close_Byte + 1,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
      end Do_Close_Container;

      procedure Do_Open_Container
        (CKind    : Container_Kind;
         Byte_Pos : Byte_Index)
      with
        Always_Terminates,
        Pre  => Valid_Input (Input)
                and then Limit = Input'Length
                and then Tape'First = 0
                and then Tape'Length <= Max_Tape_Size
                and then Tape_Cap = Tape'Length
                and then Tape_Len < Tape_Cap
                and then Tape_Initialized (Tape, Tape_Len)
                and then Depth < Options.Max_Depth
                and then Byte_Pos < Limit
                and then
                  (if CKind = Container_Array then Input (Byte_Pos) = 16#5B#
                   else Input (Byte_Pos) = 16#7B#)
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Byte_Pos,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Byte_Pos, Open_Stack, Depth, Check_Dup)
                and then
                  (if Depth = 0 then
                     Tape_Len = 0
                   elsif Open_Stack (Depth).Kind = Container_Array then
                     GStack (Depth).Done_End = Tape_Len
                     and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
                   else
                     GStack (Depth).Has_Key
                     and then GStack (Depth).Cur_Key + 1 = Tape_Len
                     and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First))
                and then
                  (if Tape_Len >= 1 then
                     Token_In_Bounds (Input, Tape (Tape_Len - 1))
                     and then Token_Gap_Start (Tape (Tape_Len - 1)) <= Byte_Pos
                     and then Valid_Inter_Token_Gap
                                (Input, Tape (Tape_Len - 1),
                                 Make_Open_Entry (CKind, Byte_Pos))),
        Post => Tape_Len = Tape_Len'Old + 1
                and then Tape_Initialized (Tape, Tape_Len)
                and then Depth = Depth'Old + 1
                and then
                  (if Depth'Old = 0 then
                     Root_Span_Matches (Input, Tape, Tape_Len, Byte_Pos)
                   else
                     Root_Span_Matches (Input, Tape, Tape_Len, Root_First))
                and then Open_Stack (Depth).Kind = CKind
                and then Token_In_Bounds (Input, Tape (Tape_Len - 1))
                and then Tape (Tape_Len - 1).Kind =
                           (if CKind = Container_Array then Tok_Array_Start
                            else Tok_Object_Start)
                and then Token_Gap_Start (Tape (Tape_Len - 1)) = Byte_Pos + 1
                and then GStack (Depth).Done_End = Tape_Len
                and then not GStack (Depth).Has_Key
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Byte_Pos + 1,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Byte_Pos + 1, Open_Stack, Depth, Check_Dup)
                and then Valid_Key_Links (Input, Tape, Tape_Len)
                and then Open_Stack (Depth).Start_Byte = Byte_Pos
                and then Key_Stack (Depth).Last_Key_Idx = No_Link
                and then
                  (for all D in 1 .. Depth'Old =>
                     Open_Stack (D) = Open_Stack'Old (D)
                     and then Key_Stack (D) = Key_Stack'Old (D))
                and then
                  (for all K in 0 .. Tape_Len'Old - 1 =>
                     (if Tape'Old (K).Kind = Tok_Key then Tape (K) = Tape'Old (K)))
      is
         Old_Len   : constant Tape_Count       := Tape_Len;
         Old_Depth : constant Depth_Range      := Depth;
         Tape_Old  : constant Tape_Array       := Tape with Ghost, Relaxed_Initialization;
         Open_Old  : constant Open_Stack_Array := Open_Stack with Ghost;
         Key_Old   : constant Key_Stack_Array  := Key_Stack with Ghost;
         TKind     : constant Token_Kind       :=
           (if CKind = Container_Array then Tok_Array_Start else Tok_Object_Start);
      begin
         Tape (Old_Len) :=
           (Kind      => TKind,
            Flags     => Flag_None,
            Reserved  => 0,
            Start_Pos => Byte_Pos,
            Length    => 1,
            Link      => No_Link);
         Tape_Len := Old_Len + 1;
         Depth    := Old_Depth + 1;

         Open_Stack (Depth) :=
           (Kind       => CKind,
            Start_Tape => Old_Len,
            Start_Byte => Byte_Pos);
         Key_Stack (Depth) :=
           (Last_Key_Idx => No_Link,
            Key_Bloom    => Bloom.Empty);

         Lemma_After_Open_Container
           (Input, Tape_Old, Tape, Old_Len, Byte_Pos,
            Open_Old, Open_Stack, Key_Old, Key_Stack, GStack,
            Old_Depth, Check_Dup, CKind, Root_First);
         Lemma_Extract_Stack_Facts
           (Input, Tape, Tape_Len, Byte_Pos + 1,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
      end Do_Open_Container;

      procedure Do_Append_Primitive (E : Tape_Entry)
      with
        Always_Terminates,
        Pre  => Valid_Input (Input)
                and then Limit = Input'Length
                and then Tape'First = 0
                and then Tape'Length <= Max_Tape_Size
                and then Tape_Cap = Tape'Length
                and then Tape_Len < Tape_Cap
                and then Tape_Initialized (Tape, Tape_Len)
                and then Pos <= Limit
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Pos,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup)
                and then
                  (if Depth = 0 then
                     Tape_Len = 0
                   elsif Open_Stack (Depth).Kind = Container_Array then
                     GStack (Depth).Done_End = Tape_Len
                     and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
                   else
                     GStack (Depth).Has_Key
                     and then GStack (Depth).Cur_Key + 1 = Tape_Len
                     and then Root_Span_Matches (Input, Tape, Tape_Len, Root_First))
                and then E.Kind in Tok_Null | Tok_False | Tok_True
                                 | Tok_Number | Tok_String
                and then Token_In_Bounds (Input, E)
                and then Token_Content_Valid (Input, E, Closed => True)
                and then Token_First_Byte (E) = Pos
                and then Token_Last_Byte (E) < Limit
                and then E.Link = No_Link
                and then
                  (if Tape_Len >= 1 then
                     Token_In_Bounds (Input, Tape (Tape_Len - 1))
                     and then Token_Gap_Start (Tape (Tape_Len - 1)) <= Pos
                     and then Valid_Inter_Token_Gap (Input, Tape (Tape_Len - 1), E)),
        Post => Tape_Len = Tape_Len'Old + 1
                and then Tape_Initialized (Tape, Tape_Len)
                and then Token_In_Bounds (Input, Tape (Tape_Len - 1))
                and then Tape (Tape_Len - 1) = E
                and then Token_Gap_Start (Tape (Tape_Len - 1)) = Token_Last_Byte (E) + 1
                and then
                  (if Depth = 0 then
                     Tape_Len = 1
                     and then Root_Closed (Tape, Tape_Len)
                     and then Root_Span_Matches (Input, Tape, Tape_Len, Token_First_Byte (E))
                     and then Root_End_Matches (Input, Tape, Tape_Len, Token_Last_Byte (E))
                   else
                     Root_Span_Matches (Input, Tape, Tape_Len, Root_First)
                     and then GStack (Depth).Done_End = Tape_Len
                     and then not GStack (Depth).Has_Key)
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Token_Last_Byte (E) + 1,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Token_Last_Byte (E) + 1,
                            Open_Stack, Depth, Check_Dup)
                and then Valid_Key_Links (Input, Tape, Tape_Len)
                and then (if Depth >= 1 then Open_Stack (Depth).Start_Byte < Token_Last_Byte (E) + 1)
                and then
                  (for all K in 0 .. Tape_Len'Old - 1 =>
                     (if Tape'Old (K).Kind = Tok_Key then Tape (K) = Tape'Old (K)))
      is
         Old_Len  : constant Tape_Count := Tape_Len;
         Tape_Old : constant Tape_Array := Tape with Ghost, Relaxed_Initialization;
      begin
         Tape (Old_Len) := E;
         Tape_Len       := Old_Len + 1;
         Lemma_After_Append_Primitive
           (Input, Tape_Old, Tape, Old_Len, Pos,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup, E, Root_First);
         Lemma_Extract_Stack_Facts
           (Input, Tape, Tape_Len, Token_Last_Byte (E) + 1,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
      end Do_Append_Primitive;

      procedure Step_After_Value (Failed : out Boolean)
      with
        Always_Terminates,
        Pre  => Valid_Input (Input)
                and then Limit = Input'Length
                and then Tape'First = 0
                and then Tape'Length <= Max_Tape_Size
                and then Tape_Cap = Tape'Length
                and then Doc_End <= Limit
                and then Doc_Toks <= Limit
                and then State_Inv
                and then Complete_Inv
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Pos,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup)
                and then State = Expect_After_Value
                and then Depth >= 1,
        Post =>
          (if Failed then
             Result.Status /= Status_Ok
             and then Result.Status /= Err_Empty_Input
             and then Diagnostic_Sound (Input, Tape_Cap, Options, Result)
             and then
               (if Doc_Valid then
                  Result.Status = Err_Tape_Full
                  and then Doc_Toks > Tape_Cap)
           else
             Pos > Pos'Old
             and then State_Inv
             and then Complete_Inv
             and then Stack_Valid
                        (Input, Tape, Tape_Len, Pos,
                         Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
             and then Partial_Tape_Valid
                        (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup))
      is
         Old_P : constant Byte_Count := Pos with Ghost;
         B     : Byte;
      begin
         Failed := False;
         Skip_Whitespace (Input, Pos);
         Lemma_Advance_Pos
           (Input, Tape, Tape_Len, Old_P, Pos,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
         Lemma_Complete_After_Skip
           (Input, Tape, Tape_Len, Old_P, Pos,
            Open_Stack, Key_Stack, Spec_Stack, Depth,
            Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
         if Pos = Limit then
            Fail (Err_Unexpected_EOF, Pos);
            Failed := True;
            return;
         end if;

         B := Input (Pos);
         if Open_Stack (Depth).Kind = Container_Array then
            if B = 16#2C# then
               Sep_Pos := Pos;
               Pos     := Pos + 1;
               Lemma_Advance_Pos
                 (Input, Tape, Tape_Len, Pos - 1, Pos,
                  Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
               Lemma_Complete_After_Comma
                 (Input, Tape, Tape_Len, Old_P, Sep_Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Depth,
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
               State := Expect_Value;
            elsif B = 16#5D# then
               if Tape_Len >= Tape_Cap then
                  Fail (Err_Tape_Full, Pos);
                  Failed := True;
                  return;
               end if;
               declare
                  Old_Len   : constant Tape_Count  := Tape_Len with Ghost;
                  Old_Depth : constant Depth_Range := Depth with Ghost;
                  Tape_Old  : constant Tape_Array  := Tape with Ghost, Relaxed_Initialization;
               begin
                  Do_Close_Container (Pos);
                  Lemma_Complete_Close_Container
                    (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos,
                     Open_Stack, Key_Stack, Spec_Stack, Old_Depth, Mode_After_Value,
                     Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
               end;
               if Depth = 0 then
                  Root_Last := Pos;
               end if;
               Pos      := Pos + 1;
               Last_End := Pos;
               State    := Expect_After_Value;
            else
               Fail (Err_Expected_Comma_Or_End, Pos);
               Failed := True;
            end if;
         else
            if B = 16#2C# then
               Sep_Pos := Pos;
               Pos     := Pos + 1;
               Lemma_Advance_Pos
                 (Input, Tape, Tape_Len, Pos - 1, Pos,
                  Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
               Lemma_Complete_After_Comma
                 (Input, Tape, Tape_Len, Old_P, Sep_Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Depth,
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
               State := Expect_Object_Key;
            elsif B = 16#7D# then
               if Tape_Len >= Tape_Cap then
                  Fail (Err_Tape_Full, Pos);
                  Failed := True;
                  return;
               end if;
               declare
                  Old_Len   : constant Tape_Count  := Tape_Len with Ghost;
                  Old_Depth : constant Depth_Range := Depth with Ghost;
                  Tape_Old  : constant Tape_Array  := Tape with Ghost, Relaxed_Initialization;
               begin
                  Do_Close_Container (Pos);
                  Lemma_Complete_Close_Container
                    (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos,
                     Open_Stack, Key_Stack, Spec_Stack, Old_Depth, Mode_After_Value,
                     Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
               end;
               if Depth = 0 then
                  Root_Last := Pos;
               end if;
               Pos      := Pos + 1;
               Last_End := Pos;
               State    := Expect_After_Value;
            else
               Fail (Err_Expected_Comma_Or_End, Pos);
               Failed := True;
            end if;
         end if;
      end Step_After_Value;

      procedure Step_Object_Key (Failed : out Boolean)
      with
        Always_Terminates,
        Pre  => Valid_Input (Input)
                and then Limit = Input'Length
                and then Tape'First = 0
                and then Tape'Length <= Max_Tape_Size
                and then Tape_Cap = Tape'Length
                and then Doc_End <= Limit
                and then Doc_Toks <= Limit
                and then State_Inv
                and then Complete_Inv
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Pos,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup)
                and then State in Expect_Object_First | Expect_Object_Key,
        Post =>
          (if Failed then
             Result.Status /= Status_Ok
             and then Result.Status /= Err_Empty_Input
             and then Diagnostic_Sound (Input, Tape_Cap, Options, Result)
             and then
               (if Doc_Valid then
                  Result.Status = Err_Tape_Full
                  and then Doc_Toks > Tape_Cap)
           else
             Pos > Pos'Old
             and then State_Inv
             and then Complete_Inv
             and then Stack_Valid
                        (Input, Tape, Tape_Len, Pos,
                         Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
             and then Partial_Tape_Valid
                        (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup))
      is
         Old_P       : constant Byte_Count := Pos with Ghost;
         End_Q       : Byte_Count with Ghost;
         Colon_P     : Byte_Count with Ghost;
         B           : Byte;
         Str_Start   : Byte_Count;
         Str_Len     : Byte_Count;
         Str_Has_Esc : Boolean;
         Key_H       : Unsigned_32;
         Next_Pos    : Byte_Count;
         Sub_Status  : Status_Code;
      begin
         Failed := False;
         Skip_Whitespace (Input, Pos);
         Lemma_Advance_Pos
           (Input, Tape, Tape_Len, Old_P, Pos,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
         Lemma_Complete_Object_Skip
           (Input, Tape, Tape_Len, Old_P, Pos,
            Open_Stack, Key_Stack, Spec_Stack, Depth, To_Mode (State),
            Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
         if Pos = Limit then
            Fail (Err_Unexpected_EOF, Pos);
            Failed := True;
            return;
         end if;

         B := Input (Pos);
         if State = Expect_Object_First and then B = 16#7D# then
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            declare
               Old_Len   : constant Tape_Count  := Tape_Len with Ghost;
               Old_Depth : constant Depth_Range := Depth with Ghost;
               Tape_Old  : constant Tape_Array  := Tape with Ghost, Relaxed_Initialization;
            begin
               Do_Close_Container (Pos);
               Lemma_Complete_Close_Container
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Old_Depth, Mode_Object_First,
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            if Depth = 0 then
               Root_Last := Pos;
            end if;
            Pos      := Pos + 1;
            Last_End := Pos;
            State    := Expect_After_Value;
            return;
         end if;

         if B = 16#22# then
            Lemma_Complete_Object_Key_Info
              (Input, Tape, Tape_Len, Old_P, Pos,
               Open_Stack, Key_Stack, Spec_Stack, Depth, To_Mode (State),
               Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks,
               End_Q, Colon_P);
            Strings.Scan_String
              (Input, Pos, Str_Start, Str_Len, Next_Pos, Str_Has_Esc, Sub_Status);
            pragma Assert
              (if Doc_Valid then
                 Sub_Status = Status_Ok
                 and then Str_Start = Pos + 1
                 and then Str_Len = End_Q - (Pos + 1)
                 and then Next_Pos = End_Q + 1);
            if Sub_Status /= Status_Ok then
               Fail (Sub_Status, Next_Pos);
               Failed := True;
               return;
            end if;

            Key_H := 0;
            if Check_Dup then
               Key_H := Strings.Hash_Json_String (Input, Str_Start, Str_Len);
               Lemma_Extract_Top_Key_Chain
                 (Input, Tape, Tape_Len, Pos, Open_Stack, Key_Stack, GStack, Depth);
               if Has_Duplicate_Key
                    (Input, Tape, Tape_Len,
                     Key_Stack (Depth).Last_Key_Idx,
                     Key_Stack (Depth).Key_Bloom,
                     Str_Start, Str_Len, Str_Has_Esc, Key_H)
               then
                  Fail (Err_Duplicate_Key, Pos);
                  Failed := True;
                  return;
               end if;
               Lemma_Wrap_Key_Not_In_Top
                 (Input, Tape, Tape_Len, Key_Stack, Depth, Str_Start, Str_Len);
            end if;

            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;

            declare
               Key_Pos  : constant Byte_Index      := Pos with Ghost;
               Old_Len  : constant Tape_Count      := Tape_Len;
               Tape_Old : constant Tape_Array      := Tape with Ghost, Relaxed_Initialization;
               Key_Old  : constant Key_Stack_Array := Key_Stack with Ghost;
               E        : constant Tape_Entry      :=
                 (Kind      => Tok_Key,
                  Flags     => (if Str_Has_Esc then Flag_Has_Escape else Flag_None),
                  Reserved  => 0,
                  Start_Pos => Str_Start,
                  Length    => Str_Len,
                  Link      => Key_Stack (Depth).Last_Key_Idx);
            begin
               if State = Expect_Object_First then
                  Lemma_Inter_Token_Gap_Ws (Input, Tape (Old_Len - 1), E);
               else
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Old_Len - 1), E, Sep_Pos, 16#2C#);
               end if;
               Tape (Old_Len) := E;
               Tape_Len       := Old_Len + 1;
               if Check_Dup then
                  Key_Stack (Depth).Key_Bloom :=
                    Bloom.Insert (Key_Stack (Depth).Key_Bloom, Key_H);
               end if;
               Key_Stack (Depth).Last_Key_Idx := Old_Len;
               Lemma_After_Append_Key
                 (Input, Tape_Old, Tape, Old_Len, Pos,
                  Open_Stack, Key_Old, Key_Stack, GStack, Depth, Check_Dup, E, Key_H, Root_First);

               Last_End := Next_Pos;
               Pos      := Next_Pos;
               Skip_Whitespace (Input, Pos);
               pragma Assert (if Doc_Valid then Pos = Colon_P);
               if Pos = Limit then
                  Fail (Err_Unexpected_EOF, Pos);
                  Failed := True;
                  return;
               end if;
               if Input (Pos) /= 16#3A# then
                  Fail (Err_Expected_Colon, Pos);
                  Failed := True;
                  return;
               end if;
               Sep_Pos := Pos;
               Pos     := Pos + 1;
               Lemma_Advance_Pos
                 (Input, Tape, Tape_Len, Next_Pos, Pos,
                  Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
               Lemma_Extract_Stack_Facts
                 (Input, Tape, Tape_Len, Pos,
                  Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
               Lemma_Complete_Object_Key_Done
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Key_Pos, Next_Pos, Sep_Pos,
                  Open_Stack, Key_Old, Key_Stack, Spec_Stack, Depth, To_Mode (State),
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
               State := Expect_Value;
            end;
         else
            Fail (Err_Expected_Key, Pos);
            Failed := True;
         end if;
      end Step_Object_Key;

      procedure Step_Value (Failed : out Boolean)
      with
        Always_Terminates,
        Pre  => Valid_Input (Input)
                and then Limit = Input'Length
                and then Tape'First = 0
                and then Tape'Length <= Max_Tape_Size
                and then Tape_Cap = Tape'Length
                and then Doc_End <= Limit
                and then Doc_Toks <= Limit
                and then State_Inv
                and then Complete_Inv
                and then Stack_Valid
                           (Input, Tape, Tape_Len, Pos,
                            Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
                and then Partial_Tape_Valid
                           (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup)
                and then State in Expect_Value | Expect_Array_First,
        Post =>
          (if Failed then
             Result.Status /= Status_Ok
             and then Diagnostic_Sound (Input, Tape_Cap, Options, Result)
             and then
               (if Doc_Valid then
                  Result.Status = Err_Tape_Full
                  and then Doc_Toks > Tape_Cap)
           else
             Pos > Pos'Old
             and then State_Inv
             and then Complete_Inv
             and then Stack_Valid
                        (Input, Tape, Tape_Len, Pos,
                         Open_Stack, Key_Stack, GStack, Depth, Check_Dup)
             and then Partial_Tape_Valid
                        (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup))
          and then
            (if Depth'Old = 0 and then All_Whitespace (Input, 0, Limit) then
               Failed and then Result.Status = Err_Empty_Input)
      is
         Old_P       : constant Byte_Count := Pos with Ghost;
         End_Val     : Byte_Count with Ghost;
         B           : Byte;
         Lit_Kind    : Token_Kind;
         Lit_Len     : Byte_Count;
         Str_Start   : Byte_Count;
         Str_Len     : Byte_Count;
         Str_Has_Esc : Boolean;
         Num_Flags   : Unsigned_8;
         Next_Pos    : Byte_Count;
         Sub_Status  : Status_Code;
      begin
         Failed := False;
         Skip_Whitespace (Input, Pos);
         Lemma_Advance_Pos
           (Input, Tape, Tape_Len, Old_P, Pos,
            Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
         pragma Assert (if Tape_Len = 0 then All_Whitespace (Input, 0, Pos));
         Lemma_Complete_Value_Skip
           (Input, Tape, Tape_Len, Old_P, Pos,
            Open_Stack, Key_Stack, Spec_Stack, Depth, To_Mode (State),
            Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks, End_Val);
         if Pos = Limit then
            if Depth = 0 then
               Fail (Err_Empty_Input, Pos);
            else
               Fail (Err_Unexpected_EOF, Pos);
            end if;
            Failed := True;
            return;
         end if;

         B := Input (Pos);

         if State = Expect_Array_First and then B = 16#5D# then
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            declare
               Old_Len   : constant Tape_Count  := Tape_Len with Ghost;
               Old_Depth : constant Depth_Range := Depth with Ghost;
               Tape_Old  : constant Tape_Array  := Tape with Ghost, Relaxed_Initialization;
            begin
               Do_Close_Container (Pos);
               Lemma_Complete_Close_Container
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Old_Depth, Mode_Array_First,
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            if Depth = 0 then
               Root_Last := Pos;
            end if;
            Pos      := Pos + 1;
            Last_End := Pos;
            State    := Expect_After_Value;
            return;
         end if;

         if B = 16#5B# then
            if Depth >= Options.Max_Depth then
               Fail (Err_Max_Depth_Exceeded, Pos);
               Failed := True;
               return;
            end if;
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            if Depth = 0 then
               Root_First := Pos;
            else
               declare
                  Open_E : constant Tape_Entry :=
                    Make_Open_Entry (Container_Array, Pos) with Ghost;
               begin
                  if State = Expect_Array_First then
                     Lemma_Inter_Token_Gap_Ws (Input, Tape (Tape_Len - 1), Open_E);
                  elsif Open_Stack (Depth).Kind = Container_Array then
                     Lemma_Inter_Token_Gap_Sep
                       (Input, Tape (Tape_Len - 1), Open_E, Sep_Pos, 16#2C#);
                  else
                     Lemma_Inter_Token_Gap_Sep
                       (Input, Tape (Tape_Len - 1), Open_E, Sep_Pos, 16#3A#);
                  end if;
               end;
            end if;
            declare
               Old_Len   : constant Tape_Count       := Tape_Len with Ghost;
               Old_Depth : constant Depth_Range      := Depth with Ghost;
               Tape_Old  : constant Tape_Array       := Tape with Ghost, Relaxed_Initialization;
               Open_Old  : constant Open_Stack_Array := Open_Stack with Ghost;
               Key_Old   : constant Key_Stack_Array  := Key_Stack with Ghost;
            begin
               Do_Open_Container (Container_Array, Pos);
               Lemma_Complete_Open_Container
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos,
                  Open_Old, Open_Stack, Key_Old, Key_Stack, Spec_Stack,
                  Old_Depth, To_Mode (State), Container_Array,
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            Pos      := Pos + 1;
            Last_End := Pos;
            State    := Expect_Array_First;

         elsif B = 16#7B# then
            if Depth >= Options.Max_Depth then
               Fail (Err_Max_Depth_Exceeded, Pos);
               Failed := True;
               return;
            end if;
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            if Depth = 0 then
               Root_First := Pos;
            else
               declare
                  Open_E : constant Tape_Entry :=
                    Make_Open_Entry (Container_Object, Pos) with Ghost;
               begin
                  if State = Expect_Array_First then
                     Lemma_Inter_Token_Gap_Ws (Input, Tape (Tape_Len - 1), Open_E);
                  elsif Open_Stack (Depth).Kind = Container_Array then
                     Lemma_Inter_Token_Gap_Sep
                       (Input, Tape (Tape_Len - 1), Open_E, Sep_Pos, 16#2C#);
                  else
                     Lemma_Inter_Token_Gap_Sep
                       (Input, Tape (Tape_Len - 1), Open_E, Sep_Pos, 16#3A#);
                  end if;
               end;
            end if;
            declare
               Old_Len   : constant Tape_Count       := Tape_Len with Ghost;
               Old_Depth : constant Depth_Range      := Depth with Ghost;
               Tape_Old  : constant Tape_Array       := Tape with Ghost, Relaxed_Initialization;
               Open_Old  : constant Open_Stack_Array := Open_Stack with Ghost;
               Key_Old   : constant Key_Stack_Array  := Key_Stack with Ghost;
            begin
               Do_Open_Container (Container_Object, Pos);
               Lemma_Complete_Open_Container
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos,
                  Open_Old, Open_Stack, Key_Old, Key_Stack, Spec_Stack,
                  Old_Depth, To_Mode (State), Container_Object,
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            Pos      := Pos + 1;
            Last_End := Pos;
            State    := Expect_Object_First;

         elsif B = 16#22# then
            Strings.Scan_String
              (Input, Pos, Str_Start, Str_Len, Next_Pos, Str_Has_Esc, Sub_Status);
            pragma Assert
              (if Doc_Valid then
                 Sub_Status = Status_Ok
                 and then Next_Pos = End_Val);
            if Sub_Status /= Status_Ok then
               Fail (Sub_Status, Next_Pos);
               Failed := True;
               return;
            end if;
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            declare
               Old_Len  : constant Tape_Count := Tape_Len with Ghost;
               Tape_Old : constant Tape_Array := Tape with Ghost, Relaxed_Initialization;
               Str_E    : constant Tape_Entry :=
                 (Kind      => Tok_String,
                  Flags     => (if Str_Has_Esc then Flag_Has_Escape else Flag_None),
                  Reserved  => 0,
                  Start_Pos => Str_Start,
                  Length    => Str_Len,
                  Link      => No_Link);
            begin
               if Depth = 0 then
                  Root_First := Pos;
                  Root_Last  := Next_Pos - 1;
               elsif State = Expect_Array_First then
                  Lemma_Inter_Token_Gap_Ws (Input, Tape (Tape_Len - 1), Str_E);
               elsif Open_Stack (Depth).Kind = Container_Array then
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Tape_Len - 1), Str_E, Sep_Pos, 16#2C#);
               else
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Tape_Len - 1), Str_E, Sep_Pos, 16#3A#);
               end if;
               Do_Append_Primitive (Str_E);
               Lemma_Complete_Append_Primitive
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos, Next_Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Depth, To_Mode (State),
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            Pos      := Next_Pos;
            Last_End := Pos;
            State    := Expect_After_Value;

         elsif B in 16#66# | 16#6E# | 16#74# then
            Scan_Literal (Input, Pos, Lit_Kind, Lit_Len, Next_Pos, Sub_Status);
            if Sub_Status /= Status_Ok then
               Fail (Sub_Status, Pos);
               Failed := True;
               return;
            end if;
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            declare
               Old_Len  : constant Tape_Count := Tape_Len with Ghost;
               Tape_Old : constant Tape_Array := Tape with Ghost, Relaxed_Initialization;
               Lit_E    : constant Tape_Entry :=
                 (Kind      => Lit_Kind,
                  Flags     => Flag_None,
                  Reserved  => 0,
                  Start_Pos => Pos,
                  Length    => Lit_Len,
                  Link      => No_Link);
            begin
               if Depth = 0 then
                  Root_First := Pos;
                  Root_Last  := Next_Pos - 1;
               elsif State = Expect_Array_First then
                  Lemma_Inter_Token_Gap_Ws (Input, Tape (Tape_Len - 1), Lit_E);
               elsif Open_Stack (Depth).Kind = Container_Array then
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Tape_Len - 1), Lit_E, Sep_Pos, 16#2C#);
               else
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Tape_Len - 1), Lit_E, Sep_Pos, 16#3A#);
               end if;
               Do_Append_Primitive (Lit_E);
               Lemma_Complete_Append_Primitive
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos, Next_Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Depth, To_Mode (State),
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            Pos      := Next_Pos;
            Last_End := Pos;
            State    := Expect_After_Value;

         elsif B = 16#2D# or else Is_Digit (B) then
            Numbers.Scan_Number (Input, Pos, Next_Pos, Num_Flags, Sub_Status);
            pragma Assert
              (if Doc_Valid then
                 Sub_Status = Status_Ok
                 and then Next_Pos = End_Val);
            if Sub_Status /= Status_Ok then
               Fail (Sub_Status, Next_Pos);
               Failed := True;
               return;
            end if;
            if Tape_Len >= Tape_Cap then
               Fail (Err_Tape_Full, Pos);
               Failed := True;
               return;
            end if;
            declare
               Old_Len  : constant Tape_Count := Tape_Len with Ghost;
               Tape_Old : constant Tape_Array := Tape with Ghost, Relaxed_Initialization;
               Num_E    : constant Tape_Entry :=
                 (Kind      => Tok_Number,
                  Flags     => Num_Flags,
                  Reserved  => 0,
                  Start_Pos => Pos,
                  Length    => Next_Pos - Pos,
                  Link      => No_Link);
            begin
               if Depth = 0 then
                  Root_First := Pos;
                  Root_Last  := Next_Pos - 1;
               elsif State = Expect_Array_First then
                  Lemma_Inter_Token_Gap_Ws (Input, Tape (Tape_Len - 1), Num_E);
               elsif Open_Stack (Depth).Kind = Container_Array then
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Tape_Len - 1), Num_E, Sep_Pos, 16#2C#);
               else
                  Lemma_Inter_Token_Gap_Sep
                    (Input, Tape (Tape_Len - 1), Num_E, Sep_Pos, 16#3A#);
               end if;
               Do_Append_Primitive (Num_E);
               Lemma_Complete_Append_Primitive
                 (Input, Tape_Old, Tape, Old_Len, Tape_Len, Old_P, Pos, Next_Pos,
                  Open_Stack, Key_Stack, Spec_Stack, Depth, To_Mode (State),
                  Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
            end;
            Pos      := Next_Pos;
            Last_End := Pos;
            State    := Expect_After_Value;

         else
            Fail (Err_Unexpected_Byte, Pos);
            Failed := True;
         end if;
      end Step_Value;

      Step_Failed : Boolean;
   begin
      Result :=
        (Status     => Err_Empty_Input,
         Tape_Len   => 0,
         Error_Pos  => 0,
         Parsed_End => 0);

      Lemma_Init_Empty (Input, Tape, Open_Stack, Key_Stack, GStack, Check_Dup);
      Lemma_Extract_Stack_Facts
        (Input, Tape, Tape_Len, Pos,
         Open_Stack, Key_Stack, GStack, Depth, Check_Dup);
      Lemma_Complete_Init
        (Input, Tape, Open_Stack, Key_Stack, Spec_Stack,
         Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);

      loop
         pragma Loop_Invariant (State_Inv);
         pragma Loop_Invariant (Complete_Inv);
         pragma Loop_Invariant
           (if All_Whitespace (Input, 0, Limit) then
              Depth = 0 and then State = Expect_Value and then Pos = 0);
         pragma Loop_Invariant
           (Stack_Valid
              (Input, Tape, Tape_Len, Pos,
               Open_Stack, Key_Stack, GStack, Depth, Check_Dup));
         pragma Loop_Invariant
           (Partial_Tape_Valid
              (Input, Tape, Tape_Len, Pos, Open_Stack, Depth, Check_Dup));
         pragma Loop_Variant (Increases => Pos);

         if State = Expect_After_Value then
            exit when Depth = 0;
            Step_After_Value (Step_Failed);
         elsif State in Expect_Object_First | Expect_Object_Key then
            Step_Object_Key (Step_Failed);
         else
            Step_Value (Step_Failed);
         end if;

         if Step_Failed then
            return;
         end if;
      end loop;

      declare
         End_Of_Value : constant Byte_Count := Pos;
      begin
         Skip_Whitespace (Input, Pos);
         Lemma_Complete_Finalize
           (Input, Tape, Tape_Len, End_Of_Value, Pos,
            Open_Stack, Key_Stack, Spec_Stack,
            Options.Max_Depth, Check_Dup, Doc_Valid, Doc_End, Doc_Toks);
         if Pos /= Limit then
            Fail (Err_Trailing_Data, Pos);
            return;
         end if;

         Lemma_Finalize_Closed_Tape
           (Input, Tape, Tape_Len, End_Of_Value,
            Open_Stack, Check_Dup, Root_First, Root_Last);

         Result :=
           (Status     => Status_Ok,
            Tape_Len   => Tape_Len,
            Error_Pos  => 0,
            Parsed_End => End_Of_Value);
      end;
   end Parse;

end Spark_Json.Parser;
