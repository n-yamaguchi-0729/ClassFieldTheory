/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.UniformWeights
public import Nyll.SchemeTheory.RingTheory.CurveCovers.MarkedSections
public import Nyll.SchemeTheory.RingTheory.CurveCovers.PivotMarkings

/-! # A split basis rigidified by markings -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

variable {J : Type*}

private lemma choose_pivot [Finite ι] [Finite J] (B : P.Reduced ι)
    (m : J → S →ₐ[k] k) (i : ι)
    (hs : ∀ x ∈ P.sections (B.w i), (∀ j, m j x = 0) → x = 0) :
    ∃ x ∈ P.sections (B.w i), IsUnit (B.b.repr x i) ∧ Determined m (P.sections (B.w i)) x := by
  let f := (B.b.coord i).restrictScalars k
  have hf : f (B.b i) ≠ 0 := by
    change B.b.repr (B.b i) i ≠ 0
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  obtain ⟨x, hx, hn, h⟩ := exists_determined m _ hs f ⟨B.b i, B.bound i, hf⟩
  change B.b.repr x i ≠ 0 at hn
  have he := eq_C_of_natDegree_le_zero (Nat.le_of_add_le_add_right
    (show (B.b.repr x i).natDegree + B.w i ≤ 0 + B.w i by simpa using B.weighted_degree hx i hn))
  refine ⟨x, hx, ?_, h⟩
  rw [he, isUnit_C, isUnit_iff_ne_zero]
  exact fun hz ↦ hn (he.trans (by rw [hz, map_zero]))

private lemma mark_reduced [Finite ι] [Finite J] (B : P.Reduced ι)
    (hmin : ∀ b : Module.Basis ι k[X] S, (∀ i, b i ∈ P.sections (B.w i)) →
      ∃ D : P.Reduced ι, D.b = b ∧ D.w = B.w)
    (m : J → S →ₐ[k] k)
    (hs : ∀ i, ∀ x ∈ P.sections (B.w i), (∀ j, m j x = 0) → x = 0) :
    ∃ D : P.Reduced ι, D.w = B.w ∧ ∀ i, Determined m (P.sections (D.w i)) (D.b i) := by
  classical
  let good := {D : P.Reduced ι | D.w = B.w}
  let marks (D : P.Reduced ι) := {i | Determined m (P.sections (B.w i)) (D.b i)}
  obtain ⟨D, hD, hmax⟩ := Set.Finite.exists_maximalFor' marks good (Set.toFinite _) ⟨B, rfl⟩
  change D.w = B.w at hD
  refine ⟨D, hD, fun i ↦ ?_⟩
  rw [hD]
  by_contra hn
  obtain ⟨x, hx, hu, hm⟩ := choose_pivot D m i (by rw [hD]; exact hs i)
  rw [hD] at hx hm
  obtain ⟨e, hei, hej⟩ := basis_pivot D.b i x hu
  have hbound (j : ι) : e j ∈ P.sections (B.w j) := by
    by_cases hj : j = i
    · rwa [hj, hei]
    · rw [hej j hj, ← hD]
      exact D.bound j
  obtain ⟨E, he, hw⟩ := hmin e hbound
  have hle : marks D ≤ marks E := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hn hj
    change Determined m _ (E.b j)
    rw [he, hej _ hji]
    exact hj
  apply hn
  apply hmax (show E ∈ good from hw) hle
  change Determined m _ (E.b i)
  rwa [he, hei]

/-- Uniform choice of a basis adapted to both charts and normalized at
markings. Each basis element is determined by its zero and unit values. -/
theorem exists_marked [Fintype ι] [Fintype J] [IsDomain S] [Module.Finite k[X] S]
    [FaithfulSMul k[X] S] [FaithfulSMul k[X] T] (P : AffinePair k S T F)
    (b : Module.Basis ι k[X] S) (hr : Module.finrank k[X] S = Module.finrank k[X] T)
    {d f : k[X]} (hd : d ≠ 0) (hf : f ≠ 0)
    (h₀ : HasDiagonal k[X] S d) (h₁ : HasDiagonal k[X] T f)
    (m : J → S →ₐ[k] k) (hm : Function.Injective fun j ↦ m j (algebraMap k[X] S X))
    (hj : Fintype.card ι * ((d.natDegree + f.natDegree) + (d.natDegree + f.natDegree)) <
      Fintype.card J) :
    ∃ B : P.SplitBasis ι, (∀ i, B.w i ≤ d.natDegree + f.natDegree) ∧
      ∀ i, Determined m (P.sections (B.w i)) (B.b i) := by
  obtain ⟨B, hmin⟩ := P.exists_reduced b
  obtain ⟨E, hE⟩ := B.split hr
  subst B
  have hw := E.weight_le hd hf h₀ h₁
  obtain ⟨D, _, hD⟩ := mark_reduced E.toReduced hmin m fun i x hx ↦
    E.toReduced.marked_zero hw m hm hj (P.sections_mono (hw i) hx)
  obtain ⟨D', rfl⟩ := D.split hr
  exact ⟨D', D'.weight_le hd hf h₀ h₁, hD⟩

end AffinePair

end Algebra.CurveCovers
