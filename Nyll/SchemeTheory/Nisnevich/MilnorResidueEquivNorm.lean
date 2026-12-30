/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNorm

/-! # Transport of Milnor norms by isomorphisms of finite extensions -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing Stacks.Chow

/-- Naturality of field norms in one weight, allowing the base field to vary. -/
def IsNormNatural (n : ℕ) : Prop :=
  ∀ {F E L M : Type u} [Field F] [Field E] [Field L] [Field M]
    [Algebra F E] [Algebra L M] [FiniteDimensional F E] [FiniteDimensional L M]
    (e : F ≃+* L) (f : E ≃+* M),
    (algebraMap L M).comp e.toRingHom = f.toRingHom.comp (algebraMap F E) →
    ∀ a : K E n, map e.toRingHom n (fieldNorm F E n a) =
      fieldNorm L M n (map f.toRingHom n a)

theorem isNormNatural_zero : IsNormNatural.{u} 0 := by
  intro F E L M _ _ _ _ _ _ _ _ e f h a
  apply (intEquiv L).injective
  have he : intEquiv L (map e.toRingHom 0 (fieldNorm F E 0 a)) =
      intEquiv F (fieldNorm F E 0 a) := DFunLike.congr_fun (map_degreeZero e.toRingHom) _
  have hf : intEquiv M (map f.toRingHom 0 a) = intEquiv E a :=
    DFunLike.congr_fun (map_degreeZero f.toRingHom) _
  rw [he, intEquiv_fieldNorm, intEquiv_fieldNorm, hf, Algebra.finrank_eq_of_equiv_equiv e f h]

theorem isNormNatural_one : IsNormNatural.{u} 1 := by
  intro F E L M _ _ _ _ _ _ _ _ e f h a
  apply (unitsEquiv L).injective
  apply Additive.toMul.injective
  have he : (toUnits (map e.toRingHom 1 (fieldNorm F E 1 a))).toMul =
      Units.map e.toRingHom.toMonoidHom (toUnits (fieldNorm F E 1 a)).toMul :=
    congrArg Additive.toMul (DFunLike.congr_fun (map_toUnits e.toRingHom) _)
  have hf : (toUnits (map f.toRingHom 1 a)).toMul =
      Units.map f.toRingHom.toMonoidHom (toUnits a).toMul :=
    congrArg Additive.toMul (DFunLike.congr_fun (map_toUnits f.toRingHom) _)
  change (toUnits _).toMul = (toUnits _).toMul
  rw [he, toUnits_fieldNorm, toUnits_fieldNorm, hf]
  exact Units.ext (e.eq_symm_apply.mp
    (Algebra.norm_eq_of_equiv_equiv e f h ((toUnits a).toMul : E)))

end AlgebraicGeometry.RingMilnor
