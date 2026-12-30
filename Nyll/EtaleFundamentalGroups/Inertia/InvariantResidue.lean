/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.Ramification.StabilizerLocalizationAction
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Lifting invariant residue classes by a weighted orbit sum -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing SchemeTheory
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

variable {A B G : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [Group G] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsMaximal]

local notation "D" => MulAction.stabilizer G Q

private theorem exists_separator (g : G) (hg : g ∉ D) :
    ∃ b : B, algebraMap B Q.ResidueField b = 1 ∧ g • b ∈ Q := by
  have hnt : g • Q ≠ ⊤ := by
    intro he
    have h : g • (1 : B) ∈ g • Q := by rw [he]; trivial
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (Ideal.smul_mem_pointwise_smul_iff.mp h))
  have hn : ¬ Q ≤ g • Q := fun h ↦ hg (hQ.eq_of_le hnt h).symm
  obtain ⟨a, ha, hna⟩ :=
    Set.not_subset.mp (show ¬ (Q : Set B) ⊆ ((g • Q : Ideal B) : Set B) from hn)
  let b := g⁻¹ • a
  let φ := algebraMap B Q.ResidueField
  have hb : φ b ≠ 0 := fun he ↦ hna (Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr
    (Ideal.algebraMap_residueField_eq_zero.mp he))
  obtain ⟨c, hc⟩ := Q.algebraMap_residueField_surjective (φ b)⁻¹
  refine ⟨b * c, by rw [map_mul, hc]; exact mul_inv_cancel₀ hb, ?_⟩
  rw [smul_mul', show g • b = a from smul_inv_smul g a]
  exact Ideal.mul_mem_right _ Q ha

/-- In characteristic zero every residue class fixed by the stabilizer
of a maximal ideal comes from the residue field of the invariant ring.
Separators remove all translates outside the stabilizer from the sum. -/
theorem exists_residue_lift_of_fixed [Algebra A B] [Finite G] [Algebra.IsInvariant A B G]
    [Q.LiesOver (maximalIdeal A)] [CharZero (ResidueField A)] (x : Q.ResidueField)
    (hx : ∀ d : D, d • x = x) :
    ∃ (f : ResidueField A →+* Q.ResidueField) (y : ResidueField A), f y = x := by
  classical
  let := Fintype.ofFinite G
  let φ := algebraMap B Q.ResidueField
  let f : ResidueField A →+* Q.ResidueField :=
    Ideal.Quotient.lift (maximalIdeal A) (φ.comp (algebraMap A B)) (by
      intro a ha
      rw [Q.over_def (maximalIdeal A)] at ha
      exact Ideal.algebraMap_residueField_eq_zero.mpr ha)
  obtain ⟨b, hb⟩ := Q.algebraMap_residueField_surjective x
  let I := Finset.univ.filter fun g : G ↦ g ∉ D
  have hs (g : G) (hg : g ∈ I) : ∃ c : B, φ c = 1 ∧ g • c ∈ Q :=
    exists_separator Q g (Finset.mem_filter.mp hg).2
  choose c hc using hs
  let w := ∏ g : I, c g.val g.property
  have hw : φ w = 1 := by
    unfold w
    rw [map_prod]
    exact Finset.prod_eq_one fun g _ ↦ (hc g.val g.property).1
  have hm (g : G) : φ (g • (w * b)) = if g ∈ D then x else 0 := by
    split
    next h =>
      let d : D := ⟨g, h⟩
      have he : φ (g • (w * b)) = d • φ (w * b) := by
        change residue (Localization.AtPrime Q) (algebraMap B _ (g • (w * b))) =
          d • residue (Localization.AtPrime Q) (algebraMap B _ (w * b))
        rw [← ResidueField.residue_smul, stabilizerLocalization_smul_algebraMap]
      rw [he, map_mul, hw, one_mul, show φ b = x from hb, hx]
    next h =>
      have hg : g ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hd : c g hg ∣ w := Finset.dvd_prod_of_mem (fun a : I ↦ c a.val a.property)
        (Finset.mem_univ (⟨g, hg⟩ : I))
      obtain ⟨a, ha⟩ := hd
      apply Ideal.algebraMap_residueField_eq_zero.mpr
      rw [ha, smul_mul', smul_mul']
      exact Ideal.mul_mem_right _ Q (Ideal.mul_mem_right _ Q (hc g hg).2)
  have hi (g : G) : g • ∑ τ : G, τ • (w * b) = ∑ τ : G, τ • (w * b) := by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun τ ↦ (mul_smul g τ _).symm
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) _ hi
  let J := Finset.univ.filter fun g : G ↦ g ∈ D
  have hn : 0 < J.card := Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.one_mem _⟩⟩
  have he : f (residue A a) = J.card • x := by
    change φ (algebraMap A B a) = _
    rw [ha, map_sum]
    simp only [hm, ← Finset.sum_filter, Finset.sum_const, J]
  refine ⟨f, (J.card : ResidueField A)⁻¹ * residue A a, ?_⟩
  rw [map_mul, he, nsmul_eq_mul, ← mul_assoc, ← map_natCast f, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one, one_mul]

end EtaleFundamentalGroups.Inertia
