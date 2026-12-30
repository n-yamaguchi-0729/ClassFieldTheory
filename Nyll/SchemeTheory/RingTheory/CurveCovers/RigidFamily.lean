/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.StationaryBasis

/-! # Rigidity of the multiplication and marking parameters -/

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
variable {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} {E : Subalgebra k (∀ i, T i)}
  {H : IsFrame (polyBasis (fun a ↦ (b a).b)) R C}
  {G : IsFrame (polyBasis (fun a ↦ (b a).e)) R E}
  {h : HasBase A C} {h' : HasBase B E} {d : R →ₗ[k] k} {i : I}
variable {J : Type*} {m : J → ∀ i, S i →ₐ[k] k}

private lemma rigid_adjoin {k I : Type*} [Field k] {s : Set (I → k)}
    {R : Subalgebra k (I → k)} (hR : R = Algebra.adjoin k s) (i : I)
    (h : ∀ d : R →ₗ[k] k, PointLeibniz (point R i) d → ∀ r : R, r.val ∈ s → d r = 0) :
    RigidPoint (point R i) := by
  subst R
  intro d hd
  ext x
  obtain ⟨x, hx⟩ := x
  change d ⟨x, hx⟩ = 0
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h d hd _ hx
  | algebraMap a => exact hd.scalar a
  | add x y hx hy ih ik =>
    change d (⟨x, hx⟩ + ⟨y, hy⟩) = 0
    rw [map_add, ih, ik, add_zero]
  | mul x y hx hy ih ik =>
    change d (⟨x, hx⟩ * ⟨y, hy⟩) = 0
    rw [hd, ih, ik, mul_zero, mul_zero, add_zero]

private lemma based_family {b : ∀ i, Module.Basis ι k[X] (S i)}
    {s : Set A} (hs : Submodule.span k[X] s = ⊤)
    (h₀ : BoundedTable b s) (hr : table b s ⊆ R) :
    ∃ C : Subalgebra k (∀ i, S i), IsFrame (polyBasis b) R C ∧
      HasBase A C := by
  obtain ⟨C, hC⟩ := h₀.exists_frame hr hs
  refine ⟨C, hC, fun a ↦ ?_⟩
  change _ ∈ C.toSubmodule
  rw [hC]
  exact h₀.base_mem hr hs a

/-- Each member of a family with fixed weights and fixed normalizing markings
defines an isolated rational point of the simultaneous parameter algebra. -/
theorem rigid_family {s : Set A} {t : Set B}
    (hs : Submodule.span k[X] s = ⊤) (ht : Submodule.span k[X] t = ⊤)
    (h₀ : BoundedTable (fun a ↦ (b a).b) s) (h₁ : BoundedTable (fun a ↦ (b a).e) t)
    (hR : R = Algebra.adjoin k (table (fun a ↦ (b a).b) s ∪ table (fun a ↦ (b a).e) t ∪
      markTable (fun a ↦ (b a).b) m))
    (hc : ClearsBase P A B) {w : ι → ℕ} (hw : ∀ a, (b a).w = w)
    (hm : ∀ j, FixedMark A (m j)) (hc' : CommonMarks (fun a ↦ (b a).b) m)
    (i : I) [FormallyEtale A (S i)] [FormallySmooth B (T i)]
    (he : ∀ l, Determined (fun j ↦ m j i) ((P i).sections (w l)) ((b i).b l)) :
    RigidPoint (point R i) := by
  have hL : table (fun a ↦ (b a).b) s ⊆ R :=
    fun _ hx ↦ hR.symm ▸ Algebra.subset_adjoin (.inl (.inl hx))
  have hT : table (fun a ↦ (b a).e) t ⊆ R :=
    fun _ hx ↦ hR.symm ▸ Algebra.subset_adjoin (.inl (.inr hx))
  have hM : markTable (fun a ↦ (b a).b) m ⊆ R :=
    fun _ hx ↦ hR.symm ▸ Algebra.subset_adjoin (.inr hx)
  obtain ⟨C, H, h⟩ := based_family hs h₀ hL
  obtain ⟨E, G, h'⟩ := based_family ht h₁ hT
  apply rigid_adjoin hR
  intro d hd
  obtain ⟨D⟩ := H.has_tangent h i hd
  obtain ⟨D'⟩ := G.has_tangent h' i hd
  have hl := D.stationary D' hd hc hw hm hM hc' he
  have hr := D.stationary_right D' hc hw hl
  rintro r ((hx | hx) | ⟨⟨j, l⟩, hx⟩)
  · exact D.table_zero (D.monomial_zero hl) r hx
  · exact D'.table_zero (D'.monomial_zero hr) r hx
  · rw [← D.column_mark hd hm hM j l r hx.symm, hl, map_zero]

end Algebra.CurveCovers
