/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.FiniteMarkedFamilies
public import Nyll.SchemeTheory.RingTheory.CurveCovers.LiftMarkings
public import Nyll.SchemeTheory.RingTheory.CurveCovers.MarkedBasis
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Finiteness of finite étale covers by two affine charts

The base admits a generically separable finite map to the projective line.
On its two charts, the two denominators of the base bound the weights on
every cover. The proof is independent of the characteristic.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {T : I → Type*} [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)]
  [∀ i, Algebra k[X] (T i)] [∀ i, IsScalarTower k k[X] (T i)]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  {P : ∀ i, AffinePair k (S i) (T i) (F i)}
  {b : ∀ i, (P i).SplitBasis ι}
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]
variable {B : Type*} [CommRing B] [Algebra k B] [Algebra k[X] B]
  [∀ i, Algebra B (T i)] [∀ i, IsScalarTower k B (T i)] [∀ i, IsScalarTower k[X] B (T i)]
variable [IsAlgClosed k] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [FaithfulSMul k[X] A]
  [Module.Finite k[X] B] [FaithfulSMul k[X] B]
  [∀ i, IsDomain (S i)] [∀ i, Module.Finite A (S i)] [∀ i, FaithfulSMul A (S i)]
  [∀ i, FaithfulSMul B (T i)]
  [∀ i, Etale A (S i)] [∀ i, Etale B (T i)]

/-- Finiteness for integral covers presented by compatible affine charts
of a fixed rank over the line. Isomorphism on just the first chart suffices
to recognize the index. -/
theorem finite_charts (hc : CompatibleBase P A B)
    {N : ℕ} (hr : ∀ i, Module.finrank k[X] (S i) = N)
    (hr' : ∀ i, Module.finrank k[X] (T i) = N)
    {d f : k[X]} (hd : d ≠ 0) (hf : f ≠ 0)
    (h₀ : HasDiagonal k[X] A d) (h₁ : HasDiagonal k[X] B f)
    (he : ∀ i j, Nonempty (S i ≃ₐ[A] S j) → i = j) : Finite I := by
  classical
  have hS (i : I) : Module.Finite k[X] (S i) := Module.Finite.trans A _
  have hfS (i : I) : FaithfulSMul k[X] (S i) :=
    FaithfulSMul.trans k[X] A (S i)
  have hfT (i : I) : FaithfulSMul k[X] (T i) :=
    FaithfulSMul.trans k[X] B (T i)
  have ht (i : I) : Module.IsTorsionFree k[X] (S i) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr (hfS i)
  let W := d.natDegree + f.natDegree
  let J := Fin (N * (W + W) + 1)
  let t : J → k := fun j ↦ Infinite.natEmbedding k j.val
  have hit : Function.Injective t :=
    fun _ _ h ↦ Fin.ext ((Infinite.natEmbedding k).injective h)
  obtain ⟨m, hm, ht'⟩ := exists_marks (A := A) (S := S) t
  have hi (i : I) : Function.Injective fun j ↦ m j i (algebraMap k[X] (S i) X) := by
    simpa only [ht'] using hit
  have hj : Fintype.card (Fin N) * (W + W) < Fintype.card J := by
      simp only [Fintype.card_fin, lt_add_iff_pos_right, Order.lt_one_iff, J]
  choose E hw hs using fun i ↦ (P i).exists_marked
    (Module.finBasisOfFinrankEq k[X] (S i) (hr i)) ((hr i).trans (hr' i).symm) hd hf
    (h₀.trans (S i)) (h₁.trans (T i)) (fun j ↦ m j i) (hi i) hj
  exact finite_marked_families (b := E) hc hw hm hs he

end Algebra.CurveCovers
