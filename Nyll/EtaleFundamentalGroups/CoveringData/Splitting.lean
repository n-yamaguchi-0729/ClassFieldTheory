/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Splitting tests, trivialization, and their behaviour on curves -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

variable {k E F Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] [Field E] [Finite E] [Field F] [Finite F] [Algebra E F]
    {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C] {p : X ⟶ Spec (.of k)}
    {z : Spec (.of Ω) ⟶ X} {x : Spec (.of E) ⟶ X}
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)}

theorem pow_mem_iff_of_coprime {A : Type*} [Group A] (H : Subgroup A) {g : A}
    {m n : ℕ} (hm : g ^ m ∈ H) (hc : n.Coprime m) : g ^ n ∈ H ↔ g ∈ H := by
  refine ⟨fun hn ↦ ?_, fun hg ↦ H.pow_mem hg n⟩
  obtain ⟨a, b, he⟩ := hc.isCoprime
  have h : g ^ (a * n + b * m : ℤ) ∈ H := by
    rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact H.mul_mem (H.zpow_mem hn a) (H.zpow_mem hm b)
  rwa [he, zpow_one] at h

theorem pow_card_mem_openNormal {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] (H : OpenNormalSubgroup A) (g : A) :
    g ^ Nat.card (A ⧸ H.toSubgroup) ∈ H := by
  apply (QuotientGroup.eq_one_iff _).mp
  change (quotientProj H) (g ^ _) = 1
  rw [map_pow, pow_card_eq_one']

theorem IsFieldFrobenius.mem_iff {a b : π₁ᵉᵗ(z)} (ha : IsFieldFrobenius z x a)
    (hb : IsFieldFrobenius z x b) (M : OpenNormalSubgroup π₁ᵉᵗ(z)) : a ∈ M ↔ b ∈ M := by
  have h {a b : π₁ᵉᵗ(z)} (u : IsFieldFrobenius z x a) (v : IsFieldFrobenius z x b)
      (h : a ∈ M) : b ∈ M := by
    obtain ⟨c, rfl⟩ := u.conjugate v
    exact M.isNormal'.conj_mem _ h c
  exact ⟨h ha hb, h hb ha⟩

omit [Finite E] in
theorem pointSubgroup_path (N : OpenNormalSubgroup π₁ᵉᵗ(z)) (x : Spec (.of E) ⟶ X)
    (s t : fiber (Spec.algebraMap E (SeparableClosure E) ≫ x) ≅ fiber z) :
    pointSubgroup N x s = pointSubgroup N x t := by
  suffices ∀ a b, pointSubgroup N x a ≤ pointSubgroup N x b from
    le_antisymm (this s t) (this t s)
  intro a b g hg
  let u := fieldSourceAbsoluteGaloisHom E (SeparableClosure E) x g
  change continuousConjAut b u ∈ N
  rw [continuousConjAut_eq_conj a b]
  exact N.isNormal'.conj_mem (continuousConjAut a u) hg _

omit [Finite E] in
theorem pointSubgroup_comp (N : OpenNormalSubgroup π₁ᵉᵗ(z))
    (i : C ⟶ X) (w : Spec (.of L) ⟶ C) (s : fiber (w ≫ i) ≅ fiber z)
    (y : Spec (.of E) ⟶ C)
    (a : fiber (Spec.algebraMap E (SeparableClosure E) ≫ y) ≅ fiber w)
    (b : fiber (Spec.algebraMap E (SeparableClosure E) ≫ (y ≫ i)) ≅ fiber z) :
    pointSubgroup N (y ≫ i) b = pointSubgroup (coverSubgroup N i w s) y a := by
  obtain ⟨t, ht⟩ := exists_repointedFieldPointGaloisHom_pushforward
    E (SeparableClosure E) L i y (y ≫ i) rfl w (w ≫ i) rfl a
  rw [pointSubgroup_path N _ b (t ≪≫ s)]
  ext g
  have he : repointedFieldPointGaloisHom E (SeparableClosure E) (y ≫ i) z (t ≪≫ s) g =
      s.conjAut (fundamentalGroupHom i w
        (repointedFieldPointGaloisHom E (SeparableClosure E) y w a g)) := by
    refine (Iso.trans_conjAut t s _).trans ?_
    exact congrArg s.conjAut (ht g)
  change repointedFieldPointGaloisHom E (SeparableClosure E) (y ≫ i) z (t ≪≫ s) g ∈ N ↔ _
  rw [he]
  rfl

namespace CoveringDatum

variable (D : CoveringDatum p)

/-- The covering associated with the normal subgroup kills the datum
on every test curve, including those with disconnected pullback. -/
def TrivializedBy (N : OpenNormalSubgroup π₁ᵉᵗ(z)) : Prop :=
  ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] {K : Type u} [Field K] [IsSepClosed K]
    (w : Spec (.of K) ⟶ Y) (s : fiber (w ≫ i) ≅ fiber z),
    coverSubgroup N i w s ≤ D.curve i w

/-- A one-sided splitting test suffices for trivialization. -/
theorem trivializedBy_of_splitting [IsSeparated p] [QuasiCompact p]
    (h : ∀ {F : Type u} [Field F] [Finite F] (y : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z y g → g ∈ N → splitsAt (D.point y)) : D.TrivializedBy N := by
  intro Y _ i _ _ K _ _ w s
  apply openNormal_le_of_frobenius (dense_fieldFrobeniusElements_curve (i ≫ p) w)
  rintro g ⟨F, _, _, y, hg⟩ hn
  exact (hg.mem_iff_splitsAt (D.curve i w) (D.compat i w y)).mpr
    (h _ ((hg.map i).conjAut z s) hn)

variable (i : C ⟶ X) [IsFinite i] [SmoothOfRelativeDimension 1 (i ≫ p)]
    (w : Spec (.of L) ⟶ C) (s : fiber (w ≫ i) ≅ fiber z)

omit [Finite k] in
/-- Agreement on a curve gives the full subgroup at each of its points. -/
theorem point_of_curve (he : coverSubgroup N i w s = D.curve i w)
    (y : Spec (.of E) ⟶ C)
    (t : fiber (Spec.algebraMap E (SeparableClosure E) ≫ (y ≫ i)) ≅ fiber z) :
    pointSubgroup N (y ≫ i) t = D.point (y ≫ i) := by
  let a := (nonempty_fiber_iso (Spec.algebraMap E (SeparableClosure E) ≫ y) w).some
  rw [pointSubgroup_comp N i w s y a t, he, D.compat]

omit [Finite k] [IsIntegral X] in
include w in
/-- Extension of the field of definition is tested by a power on the
local Galois group. A single unextended incidence over the point suffices. -/
theorem splits_extension (y : Spec (.of E) ⟶ C) (F : Type u)
    [Field F] [Finite F] [Algebra E F] :
    let := Fintype.ofFinite E
    splitsAt (D.point (Spec.algebraMap E F ≫ y ≫ i)) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E) ^ Module.finrank E F ∈
        D.point (y ≫ i) := by
  intro fin
  let a := (nonempty_fiber_iso (Spec.algebraMap E (SeparableClosure E) ≫ y) w).some
  let g := repointedFieldPointGaloisHom E (SeparableClosure E) y w a
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E)
  have hg : IsFieldFrobenius w y (g σ) :=
    ⟨SeparableClosure E, inferInstance, inferInstance, inferInstance, inferInstance, a, rfl⟩
  rw [← Category.assoc, ← (hg.extension F).mem_iff_splitsAt (D.curve i w) (D.compat i w _),
    ← D.compat i w y a]
  exact iff_of_eq (congrArg (fun b ↦ b ∈ D.curve i w) (map_pow g σ _).symm)

end CoveringDatum

end AlgebraicGeometry.FiniteEtale
