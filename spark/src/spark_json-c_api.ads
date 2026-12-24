pragma SPARK_Mode (On);

with System;

--  SPARK-verified C ABI boundary exporting the formally proved JSON parser
--  for consumption from Rust (or C/C++) via static library linking.
--
--  All argument validation, null-pointer guards, out-parameter writes, status
--  and count conversions, and termination are proved inside SPARK_Mode => On.
--  Only the four minimal raw System.Address-to-array overlay bodies in the
--  package body use SPARK_Mode => Off (the irreducible C ABI pointer-validity
--  boundary).
package Spark_Json.C_Api
  with No_Elaboration_Code_All
is
   --  Flags bitmask for spark_json_parse:
   --    bit 0 (1): Reject duplicate keys in JSON objects (strict mode).
   C_Flag_Reject_Duplicate_Keys : constant Unsigned_32 := 1;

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
   with
     Side_Effects,
     Global        => null,
     Always_Terminates,
     Export        => True,
     Convention    => C,
     External_Name => "spark_json_parse";

   function C_Unescape
     (Input_Ptr : System.Address;
      Input_Len : Unsigned_32;
      Start_Pos : Unsigned_32;
      Length    : Unsigned_32;
      Out_Ptr   : System.Address;
      Out_Cap   : Unsigned_32;
      Out_Len   : access Unsigned_32) return Unsigned_32
   with
     Side_Effects,
     Global        => null,
     Always_Terminates,
     Export        => True,
     Convention    => C,
     External_Name => "spark_json_unescape";

   function C_Parse_I64
     (Input_Ptr : System.Address;
      Input_Len : Unsigned_32;
      Start_Pos : Unsigned_32;
      Length    : Unsigned_32;
      Out_Value : access Integer_64) return Unsigned_32
   with
     Side_Effects,
     Global        => null,
     Always_Terminates,
     Export        => True,
     Convention    => C,
     External_Name => "spark_json_parse_i64";

   function C_Parse_U64
     (Input_Ptr : System.Address;
      Input_Len : Unsigned_32;
      Start_Pos : Unsigned_32;
      Length    : Unsigned_32;
      Out_Value : access Unsigned_64) return Unsigned_32
   with
     Side_Effects,
     Global        => null,
     Always_Terminates,
     Export        => True,
     Convention    => C,
     External_Name => "spark_json_parse_u64";

end Spark_Json.C_Api;
