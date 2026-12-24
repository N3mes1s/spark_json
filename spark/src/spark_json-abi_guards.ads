pragma SPARK_Mode (On);

--  Formally proved C ABI argument validation, bounds checking, flag decoding,
--  and index computation for Spark_Json.C_Api.
--
--  All integer range conversions, subtractions (Len - 1, Input_Len - Start_Pos),
--  null-pointer precondition checks, and error-code mappings execute inside
--  SPARK_Mode => On and are proved overflow-free and precondition-complete by
--  GNATprove, shrinking the unproved SPARK_Mode => Off TCB in Spark_Json.C_Api
--  to bare Address-overlay marshaling with zero arithmetic.
package Spark_Json.Abi_Guards
  with Pure, No_Elaboration_Code_All
is
   C_Flag_Reject_Duplicate_Keys : constant Unsigned_32 := 1;

   function Status_To_U32 (S : Status_Code) return Unsigned_32 is
     (Unsigned_32 (Status_Code'Pos (S)))
   with
     Global => null;

   function Count_To_U32 (N : Natural) return Unsigned_32 is
     (Unsigned_32 (N))
   with
     Global => null,
     Pre    => N <= Max_Input_Size;

   procedure Validate_Parse_Args
     (Out_Ptrs_Non_Null : Boolean;
      Input_Non_Null    : Boolean;
      Tape_Non_Null     : Boolean;
      Input_Len         : Unsigned_32;
      Tape_Cap          : Unsigned_32;
      Flags             : Unsigned_32;
      Max_Depth         : Unsigned_32;
      Ready             : out Boolean;
      Status            : out Status_Code;
      In_Last           : out Byte_Index;
      Has_Tape          : out Boolean;
      Tape_Last         : out Tape_Index;
      Options           : out Parse_Options)
   with
     Global => null,
     Always_Terminates,
     Post   =>
       (if Ready then
          Status = Status_Ok
          and then Out_Ptrs_Non_Null
          and then Input_Len >= 1
          and then Input_Len <= Max_Input_Size
          and then Input_Non_Null
          and then In_Last = Byte_Index (Input_Len - 1)
          and then Tape_Cap <= Max_Tape_Size
          and then Has_Tape = (Tape_Cap > 0)
          and then (if Has_Tape then
                      Tape_Non_Null
                      and then Tape_Last = Tape_Index (Tape_Cap - 1))
          and then Max_Depth <= Max_Nesting_Depth
          and then Options.Max_Depth = Depth_Range (Max_Depth)
          and then Options.Reject_Duplicate_Keys =
                     ((Flags and C_Flag_Reject_Duplicate_Keys) /= 0)
        else
          Status in Err_Invalid_Args | Err_Empty_Input);

   procedure Validate_Unescape_Args
     (Out_Len_Non_Null : Boolean;
      Input_Non_Null   : Boolean;
      Out_Non_Null     : Boolean;
      Input_Len        : Unsigned_32;
      Start_Pos        : Unsigned_32;
      Length           : Unsigned_32;
      Out_Cap          : Unsigned_32;
      Ready            : out Boolean;
      Status           : out Status_Code;
      In_Last          : out Byte_Index;
      Start_Out        : out Byte_Count;
      Len_Out          : out Byte_Count;
      Has_Out          : out Boolean;
      Out_Last         : out Byte_Index)
   with
     Global => null,
     Always_Terminates,
     Post   =>
       (if Ready then
          Status = Status_Ok
          and then Out_Len_Non_Null
          and then Input_Len >= 1
          and then Input_Len <= Max_Input_Size
          and then Input_Non_Null
          and then In_Last = Byte_Index (Input_Len - 1)
          and then Start_Pos <= Input_Len
          and then Length >= 1
          and then Length <= Input_Len - Start_Pos
          and then Start_Out = Byte_Count (Start_Pos)
          and then Len_Out = Byte_Count (Length)
          and then Start_Out <= In_Last + 1
          and then Len_Out <= (In_Last + 1) - Start_Out
          and then Out_Cap <= Max_Input_Size
          and then Has_Out = (Out_Cap > 0)
          and then (if Has_Out then
                      Out_Non_Null
                      and then Out_Last = Byte_Index (Out_Cap - 1))
        else
          Status in Status_Ok | Err_Invalid_Args);

   procedure Validate_Int_Args
     (Out_Val_Non_Null : Boolean;
      Input_Non_Null   : Boolean;
      Input_Len        : Unsigned_32;
      Start_Pos        : Unsigned_32;
      Length           : Unsigned_32;
      Ready            : out Boolean;
      Status           : out Status_Code;
      In_Last          : out Byte_Index;
      Start_Out        : out Byte_Count;
      Len_Out          : out Byte_Count)
   with
     Global => null,
     Always_Terminates,
     Post   =>
       (if Ready then
          Status = Status_Ok
          and then Out_Val_Non_Null
          and then Input_Len >= 1
          and then Input_Len <= Max_Input_Size
          and then Input_Non_Null
          and then In_Last = Byte_Index (Input_Len - 1)
          and then Start_Pos <= Input_Len
          and then Length >= 1
          and then Length <= Input_Len - Start_Pos
          and then Start_Out = Byte_Count (Start_Pos)
          and then Len_Out = Byte_Count (Length)
          and then Start_Out <= In_Last + 1
          and then Len_Out <= (In_Last + 1) - Start_Out
        else
          Status in Err_Invalid_Args | Err_Invalid_Number);

end Spark_Json.Abi_Guards;
