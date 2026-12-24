pragma SPARK_Mode (On);

package body Spark_Json.Bloom is

   function Insert (F : Filter; H : Unsigned_32) return Filter
   with
     Refined_Post =>
       Insert'Result =
         (Lo => F.Lo or Mask_Lo (H),
          Hi => F.Hi or Mask_Hi (H))
   is
      Res : constant Filter :=
        (Lo => F.Lo or Mask_Lo (H),
         Hi => F.Hi or Mask_Hi (H));
   begin
      pragma Assert ((Res.Lo and Mask_Lo (H)) = Mask_Lo (H));
      pragma Assert ((Res.Hi and Mask_Hi (H)) = Mask_Hi (H));
      return Res;
   end Insert;

   procedure Lemma_Insert_Monotone
     (F : Filter;
      H : Unsigned_32;
      X : Unsigned_32)
   is
      Res : constant Filter := Insert (F, H);
   begin
      pragma Assert ((Res.Lo and Mask_Lo (X)) = ((F.Lo and Mask_Lo (X)) or (Mask_Lo (H) and Mask_Lo (X))));
      pragma Assert ((Res.Hi and Mask_Hi (X)) = ((F.Hi and Mask_Hi (X)) or (Mask_Hi (H) and Mask_Hi (X))));
   end Lemma_Insert_Monotone;

end Spark_Json.Bloom;
