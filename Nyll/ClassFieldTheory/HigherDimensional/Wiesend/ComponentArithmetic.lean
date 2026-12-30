/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentPair

/-! # Reciprocity with the discrete integer degree retained -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

variable [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] {z : Spec (.of Ω) ⟶ X}

namespace ComponentSequence

variable (h : ComponentSequence p z)

local notation "A" => Additive (arithmeticFiber p z)
local notation "ρ" => reciprocity p z

/-- On the open degree-zero fibre the inverse is the inverse of geometric reciprocity.
Continuity at the identity suffices for the full group. -/
theorem continuous_pairEquiv_symm : Continuous h.pairEquiv.symm := by
  let U : Set A := {g | g.toMul.val.2 = 1}
  have ho : IsOpen U := (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_toMul))
  have hm (g : U) : Additive.ofMul g.val.toMul.val.1 ∈ GeometricKernel p z := by
    have e := (profiniteDegree_eq_intCast p z g.val.toMul.val.1
      g.val.toMul.val.2.toAdd).mpr g.val.toMul.property
    have hd : g.val.toMul.val.2.toAdd = 0 := congrArg Multiplicative.toAdd g.property
    rw [hd, Int.cast_zero] at e
    exact e
  let i : U → GeometricKernel p z := fun g => ⟨_, hm g⟩
  have hi : Continuous i := (continuous_ofMul.comp (continuous_fst.comp
    (continuous_subtypeVal.comp (continuous_toMul.comp continuous_subtypeVal)))).subtype_mk _
  have hc : ContinuousOn h.pairEquiv.symm U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine (h.continuous_includeDegreeZero.comp
      (h.degreeZeroEquiv.symm.continuous.comp hi)).congr fun g => ?_
    apply h.pairEquiv.eq_symm_apply.mpr
    apply Additive.toMul.injective
    apply Subtype.ext
    change (h.pairEquiv (h.includeDegreeZero (h.degreeZeroEquiv.symm (i g)))).toMul.val =
      g.val.toMul.val
    rw [h.pairEquiv_includeDegreeZero, ContinuousAddEquiv.apply_symm_apply]
    exact Prod.ext rfl g.property.symm
  exact continuous_of_continuousAt_zero _ (hc.continuousAt (ho.mem_nhds rfl))

/-- The separated Wiesend group is the arithmetic fibre product with discrete
integer degree. This determines the topology as well as the underlying group. -/
def arithmeticEquiv : SeparatedClasses p ≃ₜ+ A :=
  ⟨h.pairEquiv, h.continuous_pairEquiv, h.continuous_pairEquiv_symm⟩

@[simp]
theorem arithmeticEquiv_mk (a : Classes p) :
    (h.arithmeticEquiv (QuotientAddGroup.mk a)).toMul.val =
      ((ρ a).toMul, Multiplicative.ofAdd (degree p a)) := rfl

@[simp]
theorem arithmeticEquiv_symm_reciprocityPair (a : Classes p) :
    h.arithmeticEquiv.symm (reciprocityPair p z a) = QuotientAddGroup.mk a :=
  h.arithmeticEquiv.symm_apply_apply (QuotientAddGroup.mk a)

theorem arithmeticEquiv_symm_eq_iff (g : A) (a : Classes p) :
    h.arithmeticEquiv.symm g = QuotientAddGroup.mk a ↔ g.toMul.val.1 = (ρ a).toMul := by
  rw [ContinuousAddEquiv.symm_apply_eq]
  constructor
  · rintro rfl
    rfl
  · intro e
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [h.arithmeticEquiv_mk]
    refine Prod.ext e (Multiplicative.ext (zHat_intCast_injective ?_))
    have hd := (profiniteDegree_eq_intCast p z g.toMul.val.1 g.toMul.val.2.toAdd).mpr
      g.toMul.property
    rw [e, profiniteDegree_reciprocity] at hd
    exact hd.symm

theorem arithmeticEquiv_includeDegreeZero (x : DegreeZeroClasses p) :
    (h.arithmeticEquiv (h.includeDegreeZero x)).toMul.val =
      ((h.degreeZeroEquiv x).val.toMul, 1) :=
  h.pairEquiv_includeDegreeZero x

end ComponentSequence

end HigherDimensionalClassFieldTheory.Wiesend
