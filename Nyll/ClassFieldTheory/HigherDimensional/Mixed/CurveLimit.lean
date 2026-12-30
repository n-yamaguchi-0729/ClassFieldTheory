/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleEquivalence
public import Nyll.ProCGroups.InverseSystems.AdditiveQuotients

/-! # The abelian fundamental group as a limit of zero-cycle quotients

The indices are independent open conditions on all normalized curves. No
claim that they are induced by a single global ideal is used. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

open AlgebraicGeometry.FiniteEtale ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "J" => (CurveConditions p)ᵒᵈ

/-- The antitone family of relations on zero cycles. -/
theorem antitone_curveRelations :
    Antitone (fun i : J => curveRelations p (OrderDual.ofDual i)) :=
  fun _ _ h => curveRelations_mono p h

/-- The inverse system of the cycle groups with separate conditions. -/
abbrev curveSystem := discreteAddQuotientSystem _ (antitone_curveRelations p)

/-- Each projection is given by the cycle modulo the allowed curve relations. -/
def curveCycleFamily : CycleFamily p (curveSystem p) where
  map := toDiscreteAddQuotient _ (antitone_curveRelations p)
  compatible _ _ _ := rfl
  respects i := by
    apply (respectsCurveRelations_iff p _).mpr
    refine ⟨OrderDual.ofDual i, ?_⟩
    intro a ha
    exact (toDiscreteAddQuotient_eq_zero _ (antitone_curveRelations p) i a).mpr ha

theorem curveCycleFamily_surjective (i : J) :
    Function.Surjective ((curveCycleFamily p).map i) :=
  toDiscreteAddQuotient_surjective _ (antitone_curveRelations p) i

theorem curveCycleFamily_cofinal : (curveCycleFamily p).Cofinal := by
  intro U
  let L := restrictToCurves p U
  refine ⟨OrderDual.toDual L, fun a ha => ?_⟩
  have he : a ∈ curveRelations p L :=
    (toDiscreteAddQuotient_eq_zero _ (antitone_curveRelations p) (OrderDual.toDual L) a).mp ha
  rw [curveRelations_eq] at he
  exact curveSubgroup_le_restriction p U he

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    {z : Spec (.of Ω) ⟶ X}

namespace ArithmeticSequence

variable {p} (h : ArithmeticSequence p z)

include h in
theorem finite_curveQuotient (L : CurveConditions p) :
    Finite (ZeroCycle X ⧸ curveRelations p L) :=
  (curveCycleFamily p).finite_stage h (curveCycleFamily_surjective p) (OrderDual.toDual L)

/-- A cycle presentation of the entire abelianized fundamental group,
with arbitrary finite and infinite ramification allowed at the boundary. -/
def curveLimitEquiv (h : ArithmeticSequence p z) :
    (curveSystem p).inverseLimit ≃ₜ+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  (curveCycleFamily p).reciprocityEquiv h (curveCycleFamily_surjective p)
    (curveCycleFamily_cofinal p)

theorem curveLimitEquiv_symm_artin (L : CurveConditions p) (a : ZeroCycle X) :
    (curveSystem p).projection (OrderDual.toDual L) (h.curveLimitEquiv.symm (artin p z a)) =
      QuotientAddGroup.mk' (curveRelations p L) a :=
  (curveCycleFamily p).projection_reciprocityEquiv_symm_artin h (curveCycleFamily_surjective p)
    (curveCycleFamily_cofinal p) (OrderDual.toDual L) a

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
