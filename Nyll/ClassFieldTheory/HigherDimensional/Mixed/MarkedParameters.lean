/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MarkedSpecialization
import Nyll.SchemeTheory.RingTheory.SimultaneousParameters

/-! # Simultaneous marked specializations of a finite cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}} [IsIntegral X] [IsAffine X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))
    (s : Set (closedPoints X)) [Finite s]

include hr in
/-- Lift a common arithmetic progression to algebraic points on a cover,
with one rational branch on the base through each specified closed point. -/
theorem exists_marked_parameters (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (W : FiniteEtale X) [IsConnected W] [IsAffine W.left]
    {n : ℕ} (hn : Cardinal.toNat (Algebra.trdeg ℤ Γ(X, ⊤)) = n) :
    ∃ (y : Fin n → Γ(X, ⊤)) (N : ℤ), N ≠ 0 ∧ ∀ (a : Fin n → ℤ) (j : s),
      ∃ φ : Γ(W.left, ⊤) →+* Ω, HasBranch p j.val (specialization W φ) ∧
        ∀ i, φ (W.hom.appTop (y i)) = ((N * a i : ℤ) : Ω) := by
  obtain ⟨_, _⟩ := EtaleFundamentalGroups.arithmetic_section_domain p
  let t (j : s) : (⊤ : X.Opens) := ⟨j.val.val, trivial⟩
  let m (j : s) := ((isAffineOpen_top X).primeIdealOf (t j)).asIdeal
  have : ∀ j, (m j).IsMaximal := fun j ↦
    (isAffineOpen_top X).primeIdealOf_isMaximal_of_isClosed (t j) j.val.property
  have hm : Function.Injective m := by
    intro j k hjk
    apply Subtype.ext
    apply Subtype.ext
    exact ((isAffineOpen_top X).fromSpec_primeIdealOf (t j)).symm.trans
      ((congrArg (isAffineOpen_top X).fromSpec (PrimeSpectrum.ext hjk)).trans
        ((isAffineOpen_top X).fromSpec_primeIdealOf (t k)))
  let S (j : s) : Type u := X.presheaf.stalk j.val.val
  let : ∀ j, Algebra Γ(X, ⊤) (S j) := fun j ↦ X.presheaf.algebra_section_stalk (t j)
  have : ∀ j, IsLocalization.AtPrime (S j) (m j) := fun j ↦
    (isAffineOpen_top X).isLocalization_stalk (t j)
  have : ∀ j, IsRegularLocalRing (S j) := fun j ↦ hr j.val
  obtain ⟨y, N, hN, h⟩ := IsLocalization.AtPrime.exists_simultaneous_parameters m S hm hn
  refine ⟨y, N, hN, fun a j ↦ ?_⟩
  obtain ⟨A, _, _, _, _, f, hf, he⟩ := h a j
  obtain ⟨φ, hb, hv⟩ := exists_marked_specialization p Ω W j.val f hf
  refine ⟨φ, hb, fun i ↦ ?_⟩
  have hi := hv (y i - ((N * a i : ℤ) : Γ(X, ⊤))) (by
    rw [map_sub, map_intCast, map_sub, map_intCast, sub_eq_zero]
    exact he i)
  rwa [map_sub, map_intCast, map_sub, map_intCast, sub_eq_zero] at hi

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
