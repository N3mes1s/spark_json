pragma SPARK_Mode (On);

package body Spark_Json.Abi_Guards is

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
   is
   begin
      Ready     := False;
      Status    := Err_Invalid_Args;
      In_Last   := 0;
      Has_Tape  := False;
      Tape_Last := 0;
      Options   := (Reject_Duplicate_Keys => True, Max_Depth => Max_Nesting_Depth);

      if not Out_Ptrs_Non_Null then
         return;
      end if;

      if Input_Len > Max_Input_Size
        or else Tape_Cap > Max_Tape_Size
        or else Max_Depth > Max_Nesting_Depth
      then
         return;
      end if;

      if (Input_Len > 0 and then not Input_Non_Null)
        or else (Tape_Cap > 0 and then not Tape_Non_Null)
      then
         return;
      end if;

      if Input_Len = 0 then
         Status := Err_Empty_Input;
         return;
      end if;

      In_Last  := Byte_Index (Input_Len - 1);
      Has_Tape := Tape_Cap > 0;
      if Has_Tape then
         Tape_Last := Tape_Index (Tape_Cap - 1);
      end if;
      Options :=
        (Reject_Duplicate_Keys => (Flags and C_Flag_Reject_Duplicate_Keys) /= 0,
         Max_Depth             => Depth_Range (Max_Depth));
      Status := Status_Ok;
      Ready  := True;
   end Validate_Parse_Args;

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
   is
   begin
      Ready     := False;
      Status    := Err_Invalid_Args;
      In_Last   := 0;
      Start_Out := 0;
      Len_Out   := 0;
      Has_Out   := False;
      Out_Last  := 0;

      if not Out_Len_Non_Null then
         return;
      end if;

      if Input_Len > Max_Input_Size
        or else Out_Cap > Max_Input_Size
        or else Start_Pos > Input_Len
        or else Length > Input_Len - Start_Pos
      then
         return;
      end if;

      if (Input_Len > 0 and then not Input_Non_Null)
        or else (Out_Cap > 0 and then not Out_Non_Null)
      then
         return;
      end if;

      if Length = 0 then
         Status := Status_Ok;
         return;
      end if;

      In_Last   := Byte_Index (Input_Len - 1);
      Start_Out := Byte_Count (Start_Pos);
      Len_Out   := Byte_Count (Length);
      Has_Out   := Out_Cap > 0;
      if Has_Out then
         Out_Last := Byte_Index (Out_Cap - 1);
      end if;
      Status := Status_Ok;
      Ready  := True;
   end Validate_Unescape_Args;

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
   is
   begin
      Ready     := False;
      Status    := Err_Invalid_Args;
      In_Last   := 0;
      Start_Out := 0;
      Len_Out   := 0;

      if not Out_Val_Non_Null then
         return;
      end if;

      if Input_Len > Max_Input_Size
        or else Start_Pos > Input_Len
        or else Length > Input_Len - Start_Pos
        or else (Input_Len > 0 and then not Input_Non_Null)
      then
         return;
      end if;

      if Length = 0 then
         Status := Err_Invalid_Number;
         return;
      end if;

      In_Last   := Byte_Index (Input_Len - 1);
      Start_Out := Byte_Count (Start_Pos);
      Len_Out   := Byte_Count (Length);
      Status    := Status_Ok;
      Ready     := True;
   end Validate_Int_Args;

end Spark_Json.Abi_Guards;
