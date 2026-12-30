/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTensorNatural
public import StacksFrontier.AlgebraicGeometry.Chow.MilnorNorm.FieldNorm

/-!
# Norm maps on the Milnor groups presented by symbols

Transport the Bass–Tate construction along the tensor comparison. In
every weight the resulting transfer has both projection formulas. In
degrees zero and one it is multiplication by the extension degree and
the usual field norm respectively.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open Stacks.Chow Module

variable (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {n : ℕ}

local notation "ι" => algebraMap F E

/-- Transfer on Milnor K-groups using the tower of simple extensions of
`Stacks.Chow.milnorKNorm`. -/
def fieldNorm (n : ℕ) : K E n →+ K F n :=
  (tensorEquiv F n).symm.toAddMonoidHom.comp
    ((milnorKNorm F E n).comp (tensorEquiv E n).toAddMonoidHom)

theorem tensorEquiv_fieldNorm (x : K E n) :
    tensorEquiv F n (fieldNorm F E n x) = milnorKNorm F E n (tensorEquiv E n x) :=
  (tensorEquiv F n).apply_symm_apply _

theorem toMilnorRing_fieldNorm (x : K E n) :
    toMilnorRing F n (fieldNorm F E n x) = milnorKNormRing F E (toMilnorRing E n x) :=
  congrArg Subtype.val (tensorEquiv_fieldNorm F E x)

theorem fieldNorm_map (x : K F n) :
    fieldNorm F E n (map (ι) n x) = (finrank F E : ℤ) • x := by
  apply toMilnorRing_injective
  rw [toMilnorRing_fieldNorm, toMilnorRing_map, milnorKNormRing_milnorKRingMap, map_zsmul]

theorem fieldNorm_of_bijective (h : Function.Bijective (ι)) (x : K E n) :
    fieldNorm F E n x = map (RingEquiv.ofBijective (ι) h).symm.toRingHom n x := by
  apply toMilnorRing_injective
  rw [toMilnorRing_fieldNorm, toMilnorRing_map, milnorKNormRing_of_bijective h]
  rfl

theorem fieldNorm_prepend (a : Fˣ) (x : K E n) :
    fieldNorm F E (n + 1) (prepend (Units.map (ι).toMonoidHom a) x) =
      prepend a (fieldNorm F E n x) := by
  apply toMilnorRing_injective
  rw [toMilnorRing_fieldNorm, toMilnorRing_prepend, toMilnorRing_prepend, toMilnorRing_fieldNorm]
  have he := milnorKNormRing_map_mul (K := F) (milnorKSymbol F a) (toMilnorRing E n x)
  rw [milnorKRingMap_milnorKSymbol] at he
  exact he

theorem fieldNorm_prepend_map (a : Eˣ) (x : K F n) :
    fieldNorm F E (n + 1) (prepend a (map (ι) n x)) =
      prepend (Units.map (Algebra.norm F : E →* F) a) x := by
  apply toMilnorRing_injective
  rw [toMilnorRing_fieldNorm, toMilnorRing_prepend, toMilnorRing_prepend, toMilnorRing_map,
    milnorKNormRing_mul_map, milnorKNormRing_milnorKSymbol]

theorem fieldNorm_empty (a : Fin 0 → Eˣ) (b : Fin 0 → Fˣ) :
    fieldNorm F E 0 (symbol a) = (finrank F E : ℤ) • symbol b := by
  apply toMilnorRing_injective
  rw [toMilnorRing_fieldNorm, toMilnorRing_empty, milnorKNormRing_one, map_zsmul,
    toMilnorRing_empty]

theorem intEquiv_fieldNorm (x : K E 0) :
    intEquiv F (fieldNorm F E 0 x) = (finrank F E : ℤ) * intEquiv E x := by
  obtain ⟨m, rfl⟩ := (intEquiv E).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  change intEquiv F (fieldNorm F E 0 (m • symbol (fun _ => 1))) = _
  rw [map_zsmul, fieldNorm_empty F E _ (fun _ => 1), map_zsmul, map_zsmul, intEquiv_symbol,
    zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, mul_one, mul_comm]

theorem fieldNorm_ofUnits (a : Additive Eˣ) :
    fieldNorm F E 1 (ofUnits a) =
      ofUnits (Additive.ofMul (Units.map (Algebra.norm F : E →* F) a.toMul)) := by
  apply toMilnorRing_injective
  rw [toMilnorRing_fieldNorm, toMilnorRing_units, milnorKNormRing_milnorKSymbol,
    toMilnorRing_units]
  rfl

theorem toUnits_fieldNorm (x : K E 1) :
    (toUnits (fieldNorm F E 1 x)).toMul =
      Units.map (Algebra.norm F : E →* F) (toUnits x).toMul := by
  obtain ⟨a, ha⟩ := (unitsEquiv E).symm.surjective x
  change ofUnits a = x at ha
  subst x
  rw [fieldNorm_ofUnits]
  exact (congrArg Additive.toMul ((unitsEquiv F).apply_symm_apply _)).trans
    (congrArg (Units.map (Algebra.norm F : E →* F)) (congrArg Additive.toMul
      ((unitsEquiv E).apply_symm_apply a).symm))

end AlgebraicGeometry.RingMilnor
