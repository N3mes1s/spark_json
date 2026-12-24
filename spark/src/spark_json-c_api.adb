pragma SPARK_Mode (On);

with Spark_Json.Abi_Guards;
with Spark_Json.Numbers;
with Spark_Json.Parser;
with Spark_Json.Strings;

--  SPARK-verified C ABI boundary. All argument checks, null-pointer guards,
--  out-parameter writes, and status/count conversions are proved in
--  SPARK_Mode => On; only the four minimal raw System.Address overlay bodies
--  use SPARK_Mode => Off.
package body Spark_Json.C_Api is

   use Spark_Json.Abi_Guards;
   use type System.Address;

   procedure Invoke_Parse
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Has_Tape  : Boolean;
      Tape_Ptr  : System.Address;
      Tape_Last : Tape_Index;
      Opts      : Parse_Options;
      Res       : out Parse_Result)
   with
     Global => null,
     Always_Terminates,
     Pre    => Input_Ptr /= System.Null_Address
               and then (if Has_Tape then Tape_Ptr /= System.Null_Address),
     Post   => Res.Tape_Len <= (if Has_Tape then Tape_Last + 1 else 0)
               and then Res.Error_Pos <= In_Last + 1
               and then Res.Parsed_End <= In_Last + 1;

   procedure Invoke_Parse
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Has_Tape  : Boolean;
      Tape_Ptr  : System.Address;
      Tape_Last : Tape_Index;
      Opts      : Parse_Options;
      Res       : out Parse_Result)
   with
     SPARK_Mode => Off
   is
      Input_View : Byte_Array (0 .. In_Last) with Import, Address => Input_Ptr;
   begin
      if Has_Tape then
         declare
            Tape_View : Tape_Array (0 .. Tape_Last) with Import, Address => Tape_Ptr;
         begin
            Parser.Parse (Input_View, Tape_View, Opts, Res);
         end;
      else
         declare
            Empty_Tape : Tape_Array (0 .. -1);
         begin
            Parser.Parse (Input_View, Empty_Tape, Opts, Res);
         end;
      end if;
   end Invoke_Parse;

   procedure Invoke_Unescape
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Has_Out   : Boolean;
      Out_Ptr   : System.Address;
      Out_Last  : Byte_Index;
      Written   : out Byte_Count;
      St        : out Status_Code)
   with
     Global => null,
     Always_Terminates,
     Pre    => Input_Ptr /= System.Null_Address
               and then Start_Idx <= In_Last + 1
               and then Len_Val <= (In_Last + 1) - Start_Idx
               and then (if Has_Out then Out_Ptr /= System.Null_Address),
     Post   => Written <= (if Has_Out then Out_Last + 1 else 0);

   procedure Invoke_Unescape
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Has_Out   : Boolean;
      Out_Ptr   : System.Address;
      Out_Last  : Byte_Index;
      Written   : out Byte_Count;
      St        : out Status_Code)
   with
     SPARK_Mode => Off
   is
      Input_View : Byte_Array (0 .. In_Last) with Import, Address => Input_Ptr;
   begin
      if Has_Out then
         declare
            Out_View : Byte_Array (0 .. Out_Last) with Import, Address => Out_Ptr;
         begin
            Strings.Unescape_String (Input_View, Start_Idx, Len_Val, Out_View, Written, St);
         end;
      else
         declare
            Empty_Out : Byte_Array (0 .. -1);
         begin
            Strings.Unescape_String (Input_View, Start_Idx, Len_Val, Empty_Out, Written, St);
         end;
      end if;
   end Invoke_Unescape;

   procedure Invoke_Parse_I64
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Val       : out Integer_64;
      Ok        : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Input_Ptr /= System.Null_Address
               and then Start_Idx <= In_Last + 1
               and then Len_Val <= (In_Last + 1) - Start_Idx;

   procedure Invoke_Parse_I64
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Val       : out Integer_64;
      Ok        : out Boolean)
   with
     SPARK_Mode => Off
   is
      Input_View : Byte_Array (0 .. In_Last) with Import, Address => Input_Ptr;
   begin
      Numbers.Parse_I64 (Input_View, Start_Idx, Len_Val, Val, Ok);
   end Invoke_Parse_I64;

   procedure Invoke_Parse_U64
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Val       : out Unsigned_64;
      Ok        : out Boolean)
   with
     Global => null,
     Always_Terminates,
     Pre    => Input_Ptr /= System.Null_Address
               and then Start_Idx <= In_Last + 1
               and then Len_Val <= (In_Last + 1) - Start_Idx;

   procedure Invoke_Parse_U64
     (Input_Ptr : System.Address;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Val       : out Unsigned_64;
      Ok        : out Boolean)
   with
     SPARK_Mode => Off
   is
      Input_View : Byte_Array (0 .. In_Last) with Import, Address => Input_Ptr;
   begin
      Numbers.Parse_U64 (Input_View, Start_Idx, Len_Val, Val, Ok);
   end Invoke_Parse_U64;

   function C_Parse
     (Input_Ptr      : System.Address;
      Input_Len      : Unsigned_32;
      Tape_Ptr       : System.Address;
      Tape_Cap       : Unsigned_32;
      Flags          : Unsigned_32;
      Max_Depth      : Unsigned_32;
      Out_Tape_Len   : access Unsigned_32;
      Out_Error_Pos  : access Unsigned_32;
      Out_Parsed_End : access Unsigned_32) return Unsigned_32
   is
      Out_Ok    : constant Boolean :=
        Out_Tape_Len /= null and then Out_Error_Pos /= null and then Out_Parsed_End /= null;
      Ready     : Boolean;
      Guard_St  : Status_Code;
      In_Last   : Byte_Index;
      Has_Tape  : Boolean;
      Tape_Last : Tape_Index;
      Opts      : Parse_Options;
      Res       : Parse_Result;
   begin
      if Out_Ok then
         Out_Tape_Len.all   := 0;
         Out_Error_Pos.all  := 0;
         Out_Parsed_End.all := 0;
      end if;

      Validate_Parse_Args
        (Out_Ptrs_Non_Null => Out_Ok,
         Input_Non_Null    => Input_Ptr /= System.Null_Address,
         Tape_Non_Null     => Tape_Ptr /= System.Null_Address,
         Input_Len         => Input_Len,
         Tape_Cap          => Tape_Cap,
         Flags             => Flags,
         Max_Depth         => Max_Depth,
         Ready             => Ready,
         Status            => Guard_St,
         In_Last           => In_Last,
         Has_Tape          => Has_Tape,
         Tape_Last         => Tape_Last,
         Options           => Opts);
      if not Ready then
         return Status_To_U32 (Guard_St);
      end if;

      Invoke_Parse
        (Input_Ptr => Input_Ptr,
         In_Last   => In_Last,
         Has_Tape  => Has_Tape,
         Tape_Ptr  => Tape_Ptr,
         Tape_Last => Tape_Last,
         Opts      => Opts,
         Res       => Res);

      Out_Tape_Len.all   := Count_To_U32 (Res.Tape_Len);
      Out_Error_Pos.all  := Count_To_U32 (Res.Error_Pos);
      Out_Parsed_End.all := Count_To_U32 (Res.Parsed_End);
      return Status_To_U32 (Res.Status);
   end C_Parse;

   function C_Unescape
     (Input_Ptr : System.Address;
      Input_Len : Unsigned_32;
      Start_Pos : Unsigned_32;
      Length    : Unsigned_32;
      Out_Ptr   : System.Address;
      Out_Cap   : Unsigned_32;
      Out_Len   : access Unsigned_32) return Unsigned_32
   is
      Out_Ok    : constant Boolean := Out_Len /= null;
      Ready     : Boolean;
      Guard_St  : Status_Code;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Has_Out   : Boolean;
      Out_Last  : Byte_Index;
      Written   : Byte_Count;
      St        : Status_Code;
   begin
      if Out_Ok then
         Out_Len.all := 0;
      end if;

      Validate_Unescape_Args
        (Out_Len_Non_Null => Out_Ok,
         Input_Non_Null   => Input_Ptr /= System.Null_Address,
         Out_Non_Null     => Out_Ptr /= System.Null_Address,
         Input_Len        => Input_Len,
         Start_Pos        => Start_Pos,
         Length           => Length,
         Out_Cap          => Out_Cap,
         Ready            => Ready,
         Status           => Guard_St,
         In_Last          => In_Last,
         Start_Out        => Start_Idx,
         Len_Out          => Len_Val,
         Has_Out          => Has_Out,
         Out_Last         => Out_Last);
      if not Ready then
         return Status_To_U32 (Guard_St);
      end if;

      Invoke_Unescape
        (Input_Ptr => Input_Ptr,
         In_Last   => In_Last,
         Start_Idx => Start_Idx,
         Len_Val   => Len_Val,
         Has_Out   => Has_Out,
         Out_Ptr   => Out_Ptr,
         Out_Last  => Out_Last,
         Written   => Written,
         St        => St);

      Out_Len.all := Count_To_U32 (Written);
      return Status_To_U32 (St);
   end C_Unescape;

   function C_Parse_I64
     (Input_Ptr : System.Address;
      Input_Len : Unsigned_32;
      Start_Pos : Unsigned_32;
      Length    : Unsigned_32;
      Out_Value : access Integer_64) return Unsigned_32
   is
      Out_Ok    : constant Boolean := Out_Value /= null;
      Ready     : Boolean;
      Guard_St  : Status_Code;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Val       : Integer_64;
      Ok        : Boolean;
   begin
      if Out_Ok then
         Out_Value.all := 0;
      end if;

      Validate_Int_Args
        (Out_Val_Non_Null => Out_Ok,
         Input_Non_Null   => Input_Ptr /= System.Null_Address,
         Input_Len        => Input_Len,
         Start_Pos        => Start_Pos,
         Length           => Length,
         Ready            => Ready,
         Status           => Guard_St,
         In_Last          => In_Last,
         Start_Out        => Start_Idx,
         Len_Out          => Len_Val);
      if not Ready then
         return Status_To_U32 (Guard_St);
      end if;

      Invoke_Parse_I64
        (Input_Ptr => Input_Ptr,
         In_Last   => In_Last,
         Start_Idx => Start_Idx,
         Len_Val   => Len_Val,
         Val       => Val,
         Ok        => Ok);

      if Ok then
         Out_Value.all := Val;
         return Status_To_U32 (Status_Ok);
      else
         return Status_To_U32 (Err_Invalid_Number);
      end if;
   end C_Parse_I64;

   function C_Parse_U64
     (Input_Ptr : System.Address;
      Input_Len : Unsigned_32;
      Start_Pos : Unsigned_32;
      Length    : Unsigned_32;
      Out_Value : access Unsigned_64) return Unsigned_32
   is
      Out_Ok    : constant Boolean := Out_Value /= null;
      Ready     : Boolean;
      Guard_St  : Status_Code;
      In_Last   : Byte_Index;
      Start_Idx : Byte_Count;
      Len_Val   : Byte_Count;
      Val       : Unsigned_64;
      Ok        : Boolean;
   begin
      if Out_Ok then
         Out_Value.all := 0;
      end if;

      Validate_Int_Args
        (Out_Val_Non_Null => Out_Ok,
         Input_Non_Null   => Input_Ptr /= System.Null_Address,
         Input_Len        => Input_Len,
         Start_Pos        => Start_Pos,
         Length           => Length,
         Ready            => Ready,
         Status           => Guard_St,
         In_Last          => In_Last,
         Start_Out        => Start_Idx,
         Len_Out          => Len_Val);
      if not Ready then
         return Status_To_U32 (Guard_St);
      end if;

      Invoke_Parse_U64
        (Input_Ptr => Input_Ptr,
         In_Last   => In_Last,
         Start_Idx => Start_Idx,
         Len_Val   => Len_Val,
         Val       => Val,
         Ok        => Ok);

      if Ok then
         Out_Value.all := Val;
         return Status_To_U32 (Status_Ok);
      else
         return Status_To_U32 (Err_Invalid_Number);
      end if;
   end C_Parse_U64;

end Spark_Json.C_Api;
