pragma SPARK_Mode (On);

with Interfaces; use Interfaces;

package Spark_Json
  with Pure, No_Elaboration_Code_All
is
   subtype Byte is Unsigned_8;

   --  1 GiB - 1 ceiling keeps all index arithmetic well clear of 32-bit overflow.
   Max_Input_Size : constant := 16#3FFF_FFFF#;
   subtype Byte_Count is Natural range 0 .. Max_Input_Size;
   subtype Byte_Index is Natural range 0 .. Max_Input_Size - 1;
   type Byte_Array is array (Byte_Index range <>) of Byte;

   Max_Tape_Size : constant := 16#1FFF_FFFF#;
   subtype Tape_Count is Natural range 0 .. Max_Tape_Size;
   subtype Tape_Index is Natural range 0 .. Max_Tape_Size - 1;

   --  Sentinel for absent link in Tape_Entry.Link (fits identically in i32 & u32).
   No_Link : constant := 16#7FFF_FFFF#;
   subtype Link_Index is Natural range 0 .. No_Link;

   Max_Nesting_Depth : constant := 128;
   subtype Depth_Range is Natural range 0 .. Max_Nesting_Depth;

   type Status_Code is
     (Status_Ok,
      Err_Empty_Input,
      Err_Trailing_Data,
      Err_Unexpected_Byte,
      Err_Unexpected_EOF,
      Err_Invalid_Literal,
      Err_Invalid_Number,
      Err_Invalid_String,
      Err_Invalid_Escape,
      Err_Invalid_Surrogate,
      Err_Invalid_UTF8,
      Err_Max_Depth_Exceeded,
      Err_Tape_Full,
      Err_Duplicate_Key,
      Err_Expected_Colon,
      Err_Expected_Comma_Or_End,
      Err_Expected_Key,
      Err_Invalid_Args)
   with Size => 32;

   type Token_Kind is
     (Tok_Null,
      Tok_False,
      Tok_True,
      Tok_Number,
      Tok_String,
      Tok_Key,
      Tok_Array_Start,
      Tok_Array_End,
      Tok_Object_Start,
      Tok_Object_End)
   with Size => 8;

   Flag_None        : constant Unsigned_8 := 0;
   Flag_Has_Escape  : constant Unsigned_8 := 1;
   Flag_Is_Negative : constant Unsigned_8 := 2;
   Flag_Has_Frac    : constant Unsigned_8 := 4;
   Flag_Has_Exp     : constant Unsigned_8 := 8;

   --  Exact 16-byte layout matching Rust #[repr(C)] TapeEntry:
   --    byte  0:      Kind (u8)
   --    byte  1:      Flags (u8)
   --    bytes 2..3:   Reserved (u16, always 0)
   --    bytes 4..7:   Start_Pos (u32, 0 .. Max_Input_Size)
   --    bytes 8..11:  Length (u32, 0 .. Max_Input_Size)
   --    bytes 12..15: Link (u32, 0 .. Max_Tape_Size - 1 or No_Link = 0x7FFF_FFFF)
   type Tape_Entry is record
      Kind      : Token_Kind  := Tok_Null;
      Flags     : Unsigned_8  := Flag_None;
      Reserved  : Unsigned_16 := 0;
      Start_Pos : Byte_Count  := 0;
      Length    : Byte_Count  := 0;
      Link      : Link_Index  := No_Link;
   end record
   with Size => 128, Alignment => 4;

   for Tape_Entry use record
      Kind      at 0  range 0 .. 7;
      Flags     at 1  range 0 .. 7;
      Reserved  at 2  range 0 .. 15;
      Start_Pos at 4  range 0 .. 31;
      Length    at 8  range 0 .. 31;
      Link      at 12 range 0 .. 31;
   end record;

   type Tape_Array is array (Tape_Index range <>) of Tape_Entry;

   type Parse_Options is record
      Reject_Duplicate_Keys : Boolean     := True;
      Max_Depth             : Depth_Range := Max_Nesting_Depth;
   end record;

   type Parse_Result is record
      Status     : Status_Code := Status_Ok;
      Tape_Len   : Tape_Count  := 0;
      Error_Pos  : Byte_Count  := 0;
      Parsed_End : Byte_Count  := 0;
   end record;

   function Has_Escape_Flag (Flags : Unsigned_8) return Boolean is
     ((Flags and Flag_Has_Escape) /= 0);

   function Is_Whitespace (B : Byte) return Boolean is
     (B = 16#20# or else B = 16#09# or else B = 16#0A# or else B = 16#0D#);

   --  Bytes that can validly immediately follow a JSON value in RFC 8259
   --  (whitespace, ',', ']', or '}').
   function Is_Value_Delimiter (B : Byte) return Boolean is
     (Is_Whitespace (B) or else B = 16#2C# or else B = 16#5D# or else B = 16#7D#);

   function Is_Digit (B : Byte) return Boolean is
     (B in 16#30# .. 16#39#);

   function Is_Digit_1_9 (B : Byte) return Boolean is
     (B in 16#31# .. 16#39#);

   function Is_Hex_Digit (B : Byte) return Boolean is
     (B in 16#30# .. 16#39#
      or else B in 16#41# .. 16#46#
      or else B in 16#61# .. 16#66#);

   function Hex_Value (B : Byte) return Unsigned_32 is
     (if B in 16#30# .. 16#39# then Unsigned_32 (B - 16#30#)
      elsif B in 16#41# .. 16#46# then Unsigned_32 (B - 16#41#) + 10
      else Unsigned_32 (B - 16#61#) + 10)
   with
     Pre  => Is_Hex_Digit (B),
     Post => Hex_Value'Result <= 15;

   function Valid_Input (Input : Byte_Array) return Boolean is
     (Input'First = 0 and then Input'Length <= Max_Input_Size);

   function All_Whitespace
     (Input   : Byte_Array;
      From    : Byte_Count;
      To_Excl : Byte_Count) return Boolean
   is
     (for all I in From .. To_Excl - 1 => Is_Whitespace (Input (I)))
   with
     Pre => Valid_Input (Input)
            and then From <= To_Excl
            and then To_Excl <= Input'Length;

   function Is_Null_Bytes
     (Input : Byte_Array;
      S     : Byte_Count) return Boolean
   is
     (S <= Input'Length
      and then Input'Length - S >= 4
      and then Input (S)     = 16#6E#
      and then Input (S + 1) = 16#75#
      and then Input (S + 2) = 16#6C#
      and then Input (S + 3) = 16#6C#)
   with
     Pre => Valid_Input (Input);

   function Is_True_Bytes
     (Input : Byte_Array;
      S     : Byte_Count) return Boolean
   is
     (S <= Input'Length
      and then Input'Length - S >= 4
      and then Input (S)     = 16#74#
      and then Input (S + 1) = 16#72#
      and then Input (S + 2) = 16#75#
      and then Input (S + 3) = 16#65#)
   with
     Pre => Valid_Input (Input);

   function Is_False_Bytes
     (Input : Byte_Array;
      S     : Byte_Count) return Boolean
   is
     (S <= Input'Length
      and then Input'Length - S >= 5
      and then Input (S)     = 16#66#
      and then Input (S + 1) = 16#61#
      and then Input (S + 2) = 16#6C#
      and then Input (S + 3) = 16#73#
      and then Input (S + 4) = 16#65#)
   with
     Pre => Valid_Input (Input);

   function Token_In_Bounds
     (Input : Byte_Array;
      E     : Tape_Entry) return Boolean
   is
     (E.Start_Pos <= Input'Length
      and then E.Length <= Input'Length - E.Start_Pos
      and then
        (if E.Kind in Tok_String | Tok_Key then
           E.Start_Pos >= 1 and then E.Start_Pos + E.Length < Input'Length
         else
           E.Length >= 1))
   with
     Pre => Valid_Input (Input);

   function Is_Value_Start (K : Token_Kind) return Boolean is
     (K not in Tok_Key | Tok_Array_End | Tok_Object_End);

   --  Inclusive first byte of the token in Input (includes opening '"' for strings/keys).
   function Token_First_Byte (E : Tape_Entry) return Byte_Index is
     (if E.Kind in Tok_String | Tok_Key then E.Start_Pos - 1 else E.Start_Pos)
   with
     Pre => (if E.Kind in Tok_String | Tok_Key then E.Start_Pos >= 1
             else E.Start_Pos < Max_Input_Size);

   --  Inclusive last byte of the token in Input (includes closing '"' for strings/keys).
   function Token_Last_Byte (E : Tape_Entry) return Byte_Index is
     (if E.Kind in Tok_String | Tok_Key then
        E.Start_Pos + E.Length
      else
        E.Start_Pos + (E.Length - 1))
   with
     Pre => (if E.Kind in Tok_String | Tok_Key then
               E.Start_Pos < Max_Input_Size
               and then E.Length < Max_Input_Size - E.Start_Pos
             else
               E.Length >= 1
               and then E.Start_Pos <= Max_Input_Size - E.Length);

   --  First byte offset strictly after the token's own header/bytes:
   --    * Container starts (`[` / `{`): immediately after the opening delimiter.
   --    * All other tokens: immediately after `Token_Last_Byte (E)`.
   function Token_Gap_Start (E : Tape_Entry) return Byte_Count is
     (if E.Kind in Tok_Array_Start | Tok_Object_Start then
        E.Start_Pos + 1
      else
        Token_Last_Byte (E) + 1)
   with
     Pre => (if E.Kind in Tok_Array_Start | Tok_Object_Start then
               E.Start_Pos < Max_Input_Size
             elsif E.Kind in Tok_String | Tok_Key then
               E.Start_Pos < Max_Input_Size
               and then E.Length < Max_Input_Size - E.Start_Pos
             else
               E.Length >= 1
               and then E.Start_Pos <= Max_Input_Size - E.Length);

end Spark_Json;
