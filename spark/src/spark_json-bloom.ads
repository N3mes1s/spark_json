pragma SPARK_Mode (On);

--  Zero-allocation 128-bit Bloom filter over 32-bit hashes.
--  Encapsulates all 64-bit bitvector operations behind a clean algebraic contract
--  with point-wise monotonicity (no quantified bitvector axioms in callers).
package Spark_Json.Bloom
  with Pure, No_Elaboration_Code_All
is
   type Filter is private;

   function Empty return Filter
   with
     Global => null;

   function May_Contain (F : Filter; H : Unsigned_32) return Boolean
   with
     Global => null;

   function Insert (F : Filter; H : Unsigned_32) return Filter
   with
     Global => null,
     Post   => May_Contain (Insert'Result, H);

   procedure Lemma_Insert_Monotone
     (F : Filter;
      H : Unsigned_32;
      X : Unsigned_32)
   with
     Ghost,
     Global => null,
     Always_Terminates,
     Pre    => May_Contain (F, X),
     Post   => May_Contain (Insert (F, H), X);

private

   type Filter is record
      Lo : Unsigned_64 := 0;
      Hi : Unsigned_64 := 0;
   end record;

   function Mask_Lo (H : Unsigned_32) return Unsigned_64 is
     (Shift_Left (Unsigned_64'(1), Natural (H and 16#3F#)));

   function Mask_Hi (H : Unsigned_32) return Unsigned_64 is
     (Shift_Left (Unsigned_64'(1), Natural (Shift_Right (H, 6) and 16#3F#)));

   function Empty return Filter is ((Lo => 0, Hi => 0));

   function May_Contain (F : Filter; H : Unsigned_32) return Boolean is
     ((F.Lo and Mask_Lo (H)) /= 0 and then (F.Hi and Mask_Hi (H)) /= 0);

end Spark_Json.Bloom;
