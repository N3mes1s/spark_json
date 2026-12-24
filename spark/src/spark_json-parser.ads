pragma SPARK_Mode (On);

with Spark_Json.Grammar_Spec;
with Spark_Json.Proof_Model;

package Spark_Json.Parser
  with Pure, No_Elaboration_Code_All
is
   function Valid_Closed_Container_Links
     (Tape     : Tape_Array;
      Tape_Len : Tape_Count) return Boolean
   is
     (Proof_Model.Valid_Closed_Container_Links (Tape, Tape_Len))
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Monotonic_And_Contained
     (Input      : Byte_Array;
      Tape       : Tape_Array;
      Tape_Len   : Tape_Count;
      Parsed_End : Byte_Count) return Boolean
   is
     (Proof_Model.Monotonic_And_Contained (Input, Tape, Tape_Len, Parsed_End))
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Parsed_End <= Input'Length
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Valid_Closed_Tape
     (Input             : Byte_Array;
      Tape              : Tape_Array;
      Tape_Len          : Tape_Count;
      Parsed_End        : Byte_Count;
      Check_Unique_Keys : Boolean) return Boolean
   is
     (Proof_Model.Valid_Closed_Tape
        (Input, Tape, Tape_Len, Parsed_End, Check_Unique_Keys))
   with
     Ghost,
     Relaxed_Initialization => Tape,
     Pre => Valid_Input (Input)
            and then Parsed_End <= Input'Length
            and then Tape'First = 0
            and then Tape'Length <= Max_Tape_Size
            and then Tape_Len <= Tape'Length;

   function Diagnostic_Sound
     (Input    : Byte_Array;
      Tape_Cap : Tape_Count;
      Options  : Parse_Options;
      Result   : Parse_Result) return Boolean
   is
     (Result.Status /= Err_Invalid_Args
      and then Result.Tape_Len <= Tape_Cap
      and then Result.Error_Pos <= Input'Length
      and then Result.Parsed_End <= Input'Length
      and then
        (case Result.Status is
           when Status_Ok =>
             Result.Error_Pos = 0
             and then Result.Tape_Len >= 1
             and then Result.Parsed_End >= 1,
           when Err_Empty_Input =>
             Result.Parsed_End = 0
             and then Result.Tape_Len = 0
             and then Result.Error_Pos = Input'Length
             and then All_Whitespace (Input, 0, Input'Length),
           when Err_Trailing_Data =>
             Result.Parsed_End = 0
             and then Result.Tape_Len >= 1
             and then Result.Error_Pos < Input'Length
             and then not Is_Whitespace (Input (Result.Error_Pos)),
           when Err_Unexpected_Byte =>
             Result.Parsed_End = 0
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) not in
                        16#22# | 16#2D# | 16#30# .. 16#39#
                        | 16#5B# | 16#66# | 16#6E# | 16#74# | 16#7B#,
           when Err_Unexpected_EOF =>
             Result.Parsed_End = 0
             and then Result.Error_Pos = Input'Length,
           when Err_Invalid_Literal =>
             Result.Parsed_End = 0
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) in 16#66# | 16#6E# | 16#74#
             and then not Is_True_Bytes (Input, Result.Error_Pos)
             and then not Is_False_Bytes (Input, Result.Error_Pos)
             and then not Is_Null_Bytes (Input, Result.Error_Pos),
           when Err_Invalid_Number =>
             Result.Parsed_End = 0,
           when Err_Invalid_String | Err_Invalid_Escape
              | Err_Invalid_Surrogate | Err_Invalid_UTF8 =>
             Result.Parsed_End = 0,
           when Err_Max_Depth_Exceeded =>
             Result.Parsed_End = 0
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) in 16#5B# | 16#7B#,
           when Err_Tape_Full =>
             Result.Parsed_End = 0
             and then Result.Tape_Len = Tape_Cap
             and then Result.Error_Pos < Input'Length,
           when Err_Duplicate_Key =>
             Result.Parsed_End = 0
             and then Options.Reject_Duplicate_Keys
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) = 16#22#,
           when Err_Expected_Colon =>
             Result.Parsed_End = 0
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) /= 16#3A#,
           when Err_Expected_Comma_Or_End =>
             Result.Parsed_End = 0
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) /= 16#2C#,
           when Err_Expected_Key =>
             Result.Parsed_End = 0
             and then Result.Error_Pos < Input'Length
             and then Input (Result.Error_Pos) /= 16#22#,
           when Err_Invalid_Args =>
             False))
   with
     Ghost,
     Pre => Valid_Input (Input);

   --  Verified strict RFC 8259 iterative, zero-allocation JSON tape parser.
   --  Proves acceptance soundness (Status_Ok => Valid_Closed_Tape), completeness
   --  & exact capacity behavior against Grammar_Spec, rejection soundness
   --  (any non-Err_Tape_Full error => not Is_Valid_Json_Document), and semantic
   --  diagnostic soundness (Diagnostic_Sound + exact Err_Empty_Input iff).
   procedure Parse
     (Input   : Byte_Array;
      Tape    : out Tape_Array;
      Options : Parse_Options;
      Result  : out Parse_Result)
   with
     Relaxed_Initialization => Tape,
     Global                 => null,
     Always_Terminates,
     Pre    => Valid_Input (Input)
               and then Tape'First = 0
               and then Tape'Length <= Max_Tape_Size,
     Post   => Diagnostic_Sound (Input, Tape'Length, Options, Result)
               and then
                 (All_Whitespace (Input, 0, Input'Length) =
                    (Result.Status = Err_Empty_Input))
               and then
                 (if Result.Status = Status_Ok then
                    Valid_Closed_Tape
                      (Input, Tape, Result.Tape_Len, Result.Parsed_End,
                       Options.Reject_Duplicate_Keys))
               and then
                 (if Grammar_Spec.Is_Valid_Json_Document
                       (Input, Options.Max_Depth, Options.Reject_Duplicate_Keys)
                  then
                    (if Grammar_Spec.Document_Token_Count
                          (Input, Options.Max_Depth, Options.Reject_Duplicate_Keys)
                          <= Tape'Length
                     then
                       Result.Status = Status_Ok
                       and then Result.Tape_Len =
                         Grammar_Spec.Document_Token_Count
                           (Input, Options.Max_Depth, Options.Reject_Duplicate_Keys)
                       and then Result.Parsed_End =
                         Grammar_Spec.Document_End_Pos
                           (Input, Options.Max_Depth, Options.Reject_Duplicate_Keys)
                     else
                       Result.Status = Err_Tape_Full));

end Spark_Json.Parser;
