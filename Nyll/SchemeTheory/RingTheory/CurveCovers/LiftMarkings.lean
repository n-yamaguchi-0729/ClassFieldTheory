/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Jacobson.Ring
public import Nyll.SchemeTheory.RingTheory.CurveCovers.MarkedVariation

/-! # Choosing markings over distinct base values -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]

/-- Lift a rational point through a finite injective map over an algebraically
closed field. -/
lemma lift_point (S : Type*) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [FiniteType k A] [Module.Finite A S] [FaithfulSMul A S] (φ : A →ₐ[k] k) :
    ∃ ψ : S →ₐ[k] k, ∀ a, ψ (algebraMap A S a) = φ a := by
  let p := RingHom.ker (φ : A →+* k)
  have hp : p.IsMaximal := RingHom.ker_isMaximal_of_surjective (φ : A →+* k)
    (fun x ↦ ⟨algebraMap k A x, by
        simp only [RingHom.coe_coe, AlgHom.commutes, algebraMap_self, RingHom.id_apply]⟩)
  obtain ⟨q, hq, he⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) p
  let := Ideal.Quotient.field q
  have : FiniteType k S := FiniteType.trans (R := k) (S := A) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing k (S ⧸ q)
  let f : (S ⧸ q) →ₐ[k] k := IsAlgClosed.lift
  let g := f.comp (Ideal.Quotient.mkₐ k q)
  refine ⟨g, fun a ↦ ?_⟩
  have ha : a - algebraMap k A (φ a) ∈ p := by
      simp only [RingHom.mem_ker, RingHom.coe_coe, map_sub, AlgHom.commutes, algebraMap_self,
        RingHom.id_apply, sub_self, p]
  rw [Ideal.over_def q p] at ha
  have hz : g (algebraMap A S (a - algebraMap k A (φ a))) = 0 :=
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans f.map_zero
  simpa [← IsScalarTower.algebraMap_apply, sub_eq_zero] using hz

/-- Choose one lift in each fibre of the family for every marked scalar. -/
theorem exists_marks {I J : Type*} {S : I → Type*} [∀ i, CommRing (S i)]
    [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A]
    [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, Algebra A (S i)]
    [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]
    [∀ i, Module.Finite A (S i)] [∀ i, FaithfulSMul A (S i)]
    (t : J → k) :
    ∃ m : J → ∀ i, S i →ₐ[k] k, (∀ j, FixedMark A (m j)) ∧
      ∀ i j, m j i (algebraMap k[X] (S i) X) = t j := by
  have : FiniteType k A := FiniteType.trans (R := k) (S := k[X]) inferInstance inferInstance
  choose f hf using fun j ↦ lift_point A (aeval (t j) : k[X] →ₐ[k] k)
  choose m hm using fun j i ↦ lift_point (S i) (f j)
  refine ⟨m, fun j a ↦ ⟨_, fun i ↦ hm j i a⟩, fun i j ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply k[X] A (S i), hm, hf, aeval_X]

end Algebra.CurveCovers
