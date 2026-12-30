/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenTerms
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeField

/-! # Relative Milnor congruences on open neighbourhoods

Under the field identification for an open immersion, the congruence at
a point is exactly the congruence at the corresponding ambient point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

variable {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] (i : Y ⟶ Z) [IsOpenImmersion i]
    (y : Y) (I : Z.IdealSheafData)

/-- The isomorphism of fields induced by an open immersion. -/
def openFieldEquiv : Z.functionField ≃+* Y.functionField :=
  let h := denseRange_of_etale i
  RingEquiv.ofBijective (i.denseFieldMap h) (ConcreteCategory.bijective_of_isIso
    ((Z.presheaf.stalkCongr (Inseparable.of_eq (i.map_genericPoint_of_denseRange h).symm)).hom ≫
      i.stalkMap (genericPoint Y)))

theorem openFieldEquiv_apply (a : Z.functionField) :
    openFieldEquiv i a = i.denseFieldMap (denseRange_of_etale i) a := rfl

theorem openFieldEquiv_symm_stalk (t : Y.presheaf.stalk y) :
    (openFieldEquiv i).symm (algebraMap (Y.presheaf.stalk y) Y.functionField t) =
      algebraMap (Z.presheaf.stalk (i y)) Z.functionField (inv (i.stalkMap y) t) := by
  apply (openFieldEquiv i).injective
  rw [RingEquiv.apply_symm_apply, openFieldEquiv_apply, i.functionFieldMap_algebraMap_stalk]
  exact congrArg (algebraMap (Y.presheaf.stalk y) Y.functionField)
    ((asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.apply_symm_apply t).symm

omit [IsIntegral Y] [IsIntegral Z] in
theorem open_map_stalkIdeal_inv :
    ((I.comap i).stalkIdeal y).map (inv (i.stalkMap y)).hom = I.stalkIdeal (i y) := by
  rw [IdealSheafData.stalkIdeal_comap, Ideal.map_map]
  have e : (inv (i.stalkMap y)).hom.comp (i.stalkMap y).hom = RingHom.id _ :=
    RingHom.ext ((asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.symm_apply_apply)
  rw [e, Ideal.map_id]

theorem open_mem_stalkCongruence_iff (d : ℕ) (a : K Z.functionField d) :
    symbolsEquiv (openFieldEquiv i) d a ∈ stalkCongruence (I.comap i) y d ↔
      a ∈ stalkCongruence I (i y) d := by
  constructor
  · intro h
    rw [stalkCongruence, ← open_map_stalkIdeal_inv i y I]
    exact map_fractionCongruence_le (inv (i.stalkMap y)).hom (openFieldEquiv i).symm.toRingHom
      (openFieldEquiv_symm_stalk i y) ((I.comap i).stalkIdeal y) d
      ⟨symbolsEquiv (openFieldEquiv i) d a, h,
        (symbolsEquiv (openFieldEquiv i) d).symm_apply_apply a⟩
  · exact map_mem_stalkCongruence I i (denseRange_of_etale i) y a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
