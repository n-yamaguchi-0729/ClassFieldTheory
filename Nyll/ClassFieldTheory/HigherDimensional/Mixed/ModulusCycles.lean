/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleConductors

/-! # A common modulus for the curve relations

The quotient is computed from cycles on the open. At every normalized
closed curve the same ambient ideal specifies a ray group. This defines
the system without assuming the existence of conductors.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The entire family of local conditions prescribed by one coherent ideal. -/
def modulusConditions (I : Modulus U) : CurveConditions p :=
  fun C => (CurveRestriction.ofFinite q C.inclusion C.model).condition I

omit [LocallyOfFiniteType p] in
theorem modulusConditions_mono : Monotone (modulusConditions q p) :=
  fun _ _ h C => (CurveRestriction.ofFinite q C.inclusion C.model).condition_mono h

/-- The pushed-forward relations for the specified common modulus. -/
def modulusRelations (I : Modulus U) : AddSubgroup (ZeroCycle U.toScheme) :=
  curveRelations p (modulusConditions q p I)

theorem antitone_modulusRelations :
    Antitone (fun i : (Modulus U)ᵒᵈ => modulusRelations q p (OrderDual.ofDual i)) :=
  fun _ _ h => curveRelations_mono p (modulusConditions_mono q p h)

/-- Zero cycles modulo the common ideal congruences, with all transition maps. -/
abbrev modulusSystem := discreteAddQuotientSystem _ (antitone_modulusRelations q p)

/-- The cycle family defined by the common moduli. -/
def modulusFamily : CycleFamily p (modulusSystem q p) where
  map := toDiscreteAddQuotient _ (antitone_modulusRelations q p)
  compatible _ _ _ := rfl
  respects i := by
    apply (respectsCurveRelations_iff p _).mpr
    refine ⟨modulusConditions q p (OrderDual.ofDual i), ?_⟩
    intro a ha
    exact (toDiscreteAddQuotient_eq_zero _ (antitone_modulusRelations q p) i a).mpr ha

theorem modulusFamily_surjective (i : (Modulus U)ᵒᵈ) :
    Function.Surjective ((modulusFamily q p).map i) :=
  toDiscreteAddQuotient_surjective _ (antitone_modulusRelations q p) i

theorem modulusFamily_ker (i : (Modulus U)ᵒᵈ) :
    ((modulusFamily q p).map i).ker = modulusRelations q p (OrderDual.ofDual i) := by
  ext a
  exact toDiscreteAddQuotient_eq_zero _ (antitone_modulusRelations q p) i a

variable [IsIntegral U.toScheme] [IsNormal U.toScheme]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField)

include e in
omit [LocallyOfFiniteType p] in
/-- Every finite selection of curve neighbourhoods admits a common power. -/
theorem exists_modulusConditions_le_on (L : CurveConditions p) (s : Finset (ClosedCurve p)) :
    ∃ n, ∀ C ∈ s, modulusConditions q p (boundaryPower U n) C ≤ L C := by
  have := q.arithmetic_noetherian
  have ha (C : ClosedCurve p) : ∃ i, modulusConditions q p (boundaryPower U i) C ≤ L C :=
    (CurveRestriction.ofFinite q C.inclusion C.model).exists_powerCondition_le e (L C)
  choose n hn using ha
  refine ⟨s.sup n, fun C hC => le_trans ?_ (hn C)⟩
  exact modulusConditions_mono q p (boundaryPower_mono U (Finset.le_sup (f := n) hC)) C

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
