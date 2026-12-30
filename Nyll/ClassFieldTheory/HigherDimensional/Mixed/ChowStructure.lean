/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperVertical
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowGeneration
public import Nyll.SchemeTheory.Cycles.Zero.PositiveDegree

/-! # Kerz–Schmidt 9.1, the structure of the arithmetic Chow group -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "A" => IntegerChowZero p

omit [IsSeparated p] in
theorem infinite_of_properVertical [Nonempty X] (h : ProperVertical p) : Infinite A := by
  obtain ⟨v, c, _, _⟩ := h
  have : Nonempty X.reduction := by
    obtain ⟨x, _⟩ := X.surjective_reductionι (Classical.arbitrary X)
    exact ⟨x⟩
  let e := (IntegerChowZero.reductionEquiv p).symm.trans
    (IntegerChowZero.fieldEquiv (X.reductionι ≫ p) c)
  obtain ⟨a, ha⟩ := ChowZero.exists_positive_degree c
  apply not_finite_iff_infinite.mp
  intro hf
  have := Finite.of_surjective _ e.surjective
  exact ha.ne' (intHom_zero_of_finite (ChowZero.degree c) a)

variable [ConnectedSpace X]

theorem exists_integerChowZero_equiv [Infinite (IntegerChowZero p)] :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B), Nonempty (A ≃+ ℤ × B) := by
  have := p.arithmetic_jacobson
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set X))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  have := integerChowZero_fg p
  exact exists_int_prod_finite (IntegerChowZero.classOf p (ZeroCycle.point ⟨x, hx⟩))
    (fun g => intHom_zero_of_point p g ⟨x, hx⟩)

/-- The obstruction to finiteness is exactly a proper reduction over one
closed prime. -/
theorem infinite_integerChowZero_iff : Infinite A ↔ ProperVertical p := by
  refine ⟨fun h => ?_, infinite_of_properVertical p⟩
  obtain ⟨B, _, _, ⟨e⟩⟩ := exists_integerChowZero_equiv p
  let f := (AddMonoidHom.fst ℤ B).comp e.toAddMonoidHom
  apply properVertical_of_intHom_ne_zero p f
  intro he
  obtain ⟨a, ha⟩ := e.surjective (1, 0)
  have hone : f a = 1 := congrArg Prod.fst ha
  exact one_ne_zero (hone.symm.trans (DFunLike.congr_fun he a))

theorem finite_integerChowZero_iff : Finite A ↔ ¬ ProperVertical p := by
  rw [← infinite_integerChowZero_iff, not_infinite_iff_finite]

/-- **Kerz–Schmidt, Theorem 9.1**, including both implications of
the rank criterion, with no regularity or irreducibility assumptions. -/
theorem integerChowZero_structure :
    Module.Finite ℤ A ∧ (Finite A ↔ ¬ ProperVertical p) ∧
      ((∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B), Nonempty (A ≃+ ℤ × B)) ↔
        ProperVertical p) := by
  refine ⟨integerChowZero_fg p, finite_integerChowZero_iff p, ?_⟩
  rw [← infinite_integerChowZero_iff]
  constructor
  · rintro ⟨B, _, _, ⟨e⟩⟩
    exact Infinite.of_injective (fun n : ℤ => e.symm (n, 0)) fun _ _ h =>
      congrArg Prod.fst (e.symm.injective h)
  · intro _
    exact exists_integerChowZero_equiv p

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
