/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRayConditions
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLimit

/-! # Recovery from finite ray depths on the curves

The index is a function from closed curves to natural numbers, allowing
unbounded variation of the depth with the curve. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

open AlgebraicGeometry.FiniteEtale ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "J" => ClosedCurve p → ℕ

/-- Restrict the conditions to powers of the reduced boundaries. -/
def rayConditions (n : J) : (CurveConditions p)ᵒᵈ :=
  OrderDual.toDual fun C => C.model.rayCondition (n C)

omit [LocallyOfFiniteType p] in
theorem rayConditions_mono : Monotone (rayConditions p) :=
  fun _ _ h C => C.model.rayCondition_antitone (h C)

/-- The stages are zero cycles modulo norms of relations on curves at
the specified positive depths. -/
def rayCycleSystem : InverseSystem.{u, u} (I := J) :=
  (curveSystem p).reindex _ (rayConditions_mono p)

instance (n : J) : AddCommGroup ((rayCycleSystem p).X n) :=
  inferInstanceAs (AddCommGroup ((curveSystem p).X (rayConditions p n)))

instance (n : J) : DiscreteTopology ((rayCycleSystem p).X n) := ⟨rfl⟩

instance : IsAddGroupSystem (rayCycleSystem p) where
  map_zero {_ _} h := IsAddGroupSystem.map_zero (S := curveSystem p) (rayConditions_mono p h)
  map_add {_ _} h := IsAddGroupSystem.map_add (S := curveSystem p) (rayConditions_mono p h)
  map_neg {_ _} h := IsAddGroupSystem.map_neg (S := curveSystem p) (rayConditions_mono p h)

variable [IsIntegral X] [IsNormal X] {F : Type v} [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] (e : F →+* X.functionField)

omit [LocallyOfFiniteType p] in
include e in
theorem rayConditions_cofinal (L : (CurveConditions p)ᵒᵈ) :
    ∃ n, L ≤ rayConditions p n := by
  choose n hn using fun C : ClosedCurve p =>
    C.model.exists_rayCondition_le e C.inclusion (OrderDual.ofDual L C)
  exact ⟨n, hn⟩

/-- Specializing to powers loses no classes in the projective limit. -/
def rayReindexEquiv (e : F →+* X.functionField) :
    (curveSystem p).inverseLimit ≃ₜ+ (rayCycleSystem p).inverseLimit where
  toHomeomorph := (curveSystem p).homeomorph_reindex_cofinal _
    (rayConditions_mono p) directed_id (rayConditions_cofinal p e)
  map_add' _ _ := (rayCycleSystem p).ext (fun _ => rfl)

namespace ArithmeticSequence

variable {p} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {z : Spec (.of Ω) ⟶ X}
    (h : ArithmeticSequence p z)

/-- Reciprocity by finite ray quotients, allowing arbitrary ramification
at the omitted primes. -/
def rayCycleEquiv (e : F →+* X.functionField) (h : ArithmeticSequence p z) :
    (rayCycleSystem p).inverseLimit ≃ₜ+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  (rayReindexEquiv p e).symm.trans h.curveLimitEquiv

theorem rayCycleEquiv_symm_artin (n : ClosedCurve p → ℕ) (a : ZeroCycle X) :
    (rayCycleSystem p).projection n ((h.rayCycleEquiv e).symm (artin p z a)) =
      QuotientAddGroup.mk' (curveRelations p (OrderDual.ofDual (rayConditions p n))) a :=
  h.curveLimitEquiv_symm_artin (OrderDual.ofDual (rayConditions p n)) a

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
