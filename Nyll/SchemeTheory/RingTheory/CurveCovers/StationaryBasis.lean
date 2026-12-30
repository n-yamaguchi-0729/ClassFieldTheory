/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.MarkedParameters
public import Nyll.SchemeTheory.RingTheory.CurveCovers.BasisTransition
public import Nyll.SchemeTheory.RingTheory.CurveCovers.PivotMarkings

/-! # Vanishing of the variation of a marked basis -/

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

/-- Zero and unit markings on the first chart are shared by the family. -/
def CommonMarks (b : ∀ i, Module.Basis ι k[X] (S i)) (m : J → ∀ i, S i →ₐ[k] k) : Prop :=
  ∀ i l j, m j i (b i l) = 0 ∨ m j i (b i l) = 1 → ∀ a, m j a (b a l) = m j i (b i l)

/-- Every column of the first chart is stationary. Its variation is a section
of the original pole bound, vanishing at all its normalizing markings. -/
theorem RelativeTangent.stationary [FormallyUnramified A (S i)]
    (D : RelativeTangent H h i d) (D' : RelativeTangent G h' i d)
    (hd : PointLeibniz (point R i) d) (hc : ClearsBase P A B)
    {w : ι → ℕ} (hw : ∀ a, (b a).w = w)
    (hm : ∀ j, FixedMark A (m j)) (hr : markTable (fun a ↦ (b a).b) m ⊆ R)
    (hs : CommonMarks (fun a ↦ (b a).b) m)
    (he : ∀ l, Determined (fun j ↦ m j i) ((P i).sections (w l)) ((b i).b l))
    (l : ι) : D.D (H.vec (0, l)) = 0 := by
  apply he l
  · refine ⟨D'.D (G.vec (0, l)), ?_⟩
    rw [← D.transition D' hc hw 0 l, zero_add, ← mul_assoc, AffinePair.cancel, one_mul]
  · intro j hj
    let c := m j i ((b i).b l)
    have hv : (algebraMap k R c).val = fun a ↦ m j a ((b a).b l) :=
      funext fun a ↦ (hs i l j hj a).symm
    exact (D.column_mark hd hm hr j l _ hv).trans (hd.scalar c)

omit [Algebra k[X] A] [∀ i, IsScalarTower k[X] A (S i)] in
/-- The reciprocal basis is stationary by the transition rule. -/
theorem RelativeTangent.stationary_right [FormallyUnramified A (S i)]
    (D : RelativeTangent H h i d) (D' : RelativeTangent G h' i d)
    (hc : ClearsBase P A B) {w : ι → ℕ} (hw : ∀ a, (b a).w = w)
    (hz : ∀ j, D.D (H.vec (0, j)) = 0) (l : ι) : D'.D (G.vec (0, l)) = 0 := by
  apply (P i).ir
  rw [← D.transition D' hc hw 0 l, hz, map_zero, mul_zero, map_zero]

end Algebra.CurveCovers
