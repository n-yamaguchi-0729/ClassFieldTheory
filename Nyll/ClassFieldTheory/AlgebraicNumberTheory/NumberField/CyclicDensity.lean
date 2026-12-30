/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.SplitDensity

/-! # Recovering generators of cyclic groups from splitting densities -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace ArithmeticDensity

variable {X G : Type*} {q : X → ℕ} [Finite G]

/-- Agreement between the density on the source and relative cardinality
in a finite quotient. -/
def HasProportion (q : X → ℕ) (a : X → G) (S : Set G) : Prop :=
  Tendsto (proportion q (a ⁻¹' S)) (𝓝[>] 1) (𝓝 ((S.ncard : ℝ) / Nat.card G))

variable (hq : PrimeAsymptotic q) {a : X → G} {S T : Set G}

include hq

omit [Finite G] in
private theorem proportion_union (hd : Disjoint S T) :
    ∀ᶠ s in 𝓝[>] 1, proportion q (a ⁻¹' (S ∪ T)) s =
      proportion q (a ⁻¹' S) s + proportion q (a ⁻¹' T) s := by
  filter_upwards [hq.summable] with s hs
  unfold proportion
  rw [Set.preimage_union, Set.indicator_union_of_disjoint (hd.preimage a),
    (hs.indicator _).tsum_add (hs.indicator _), add_div]

theorem HasProportion.union (hd : Disjoint S T)
    (hS : HasProportion q a S) (hT : HasProportion q a T) : HasProportion q a (S ∪ T) := by
  unfold HasProportion at *
  rw [Set.ncard_union_eq hd, Nat.cast_add, add_div]
  exact (hS.add hT).congr' ((proportion_union hq (a := a) hd).mono fun _ he ↦ he.symm)

theorem HasProportion.of_union (hd : Disjoint S T)
    (h : HasProportion q a (S ∪ T)) (hT : HasProportion q a T) : HasProportion q a S := by
  unfold HasProportion at *
  rw [Set.ncard_union_eq hd, Nat.cast_add, add_div] at h
  have ht := h.sub hT
  rw [add_sub_cancel_right] at ht
  apply ht.congr'
  filter_upwards [proportion_union hq (a := a) hd] with s hs
  rw [hs, add_sub_cancel_right]

variable [Group G] (a)
    (h : ∀ H : Subgroup G, HasProportion q a (H : Set G))

include h in
/-- Inversion on the subgroup lattice. Each generator set has the
expected density whenever all subgroup tests do. -/
theorem generator_density (H : Subgroup G) :
    HasProportion q a {g | Subgroup.zpowers g = H} := by
  classical
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    let B := {g : G | Subgroup.zpowers g = H}
    let T (I : Set (Subgroup G)) := {g : G | Subgroup.zpowers g ∈ I}
    have hu (I : Set (Subgroup G)) (hI : I.Finite) (hs : I ⊆ Set.Iio H) :
        HasProportion q a (T I) := by
      induction I, hI using Set.Finite.induction_on with
      | empty =>
        simp only [HasProportion, Set.mem_empty_iff_false, Set.ofPred_false, Set.preimage_empty,
            Set.ncard_empty, CharP.cast_eq_zero, zero_div, T]
        simpa only [show proportion q ∅ = fun _ ↦ 0 by
            funext
            simp only [proportion, Set.mem_empty_iff_false, not_false_eq_true,
              Set.indicator_of_notMem, tsum_zero, zero_div]] using
          (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (1 : ℝ)))
      | @insert K I hk _ ht =>
        have hu : T (insert K I) = {g | Subgroup.zpowers g = K} ∪ T I := rfl
        rw [hu]
        exact HasProportion.union hq
          (Set.disjoint_left.mpr fun _ he hi ↦ hk ((show Subgroup.zpowers _ = K from he) ▸ hi))
          (ih K (hs (Set.mem_insert K I))) (ht ((Set.subset_insert _ _).trans hs))
    have he : (H : Set G) = B ∪ T (Set.Iio H) := by
      ext g
      change g ∈ H ↔ Subgroup.zpowers g = H ∨ Subgroup.zpowers g < H
      rw [← Subgroup.zpowers_le, or_comm, le_iff_lt_or_eq]
    have hd : Disjoint B (T (Set.Iio H)) := by
      refine Set.disjoint_left.mpr fun g hg ht ↦ ?_
      exact (show Subgroup.zpowers g < H from ht).ne hg
    exact HasProportion.of_union hq hd (he ▸ h H) (hu _ (Set.toFinite _) Set.Subset.rfl)

omit hq [Group G] in
theorem HasProportion.exists_mem (hS : HasProportion q a S) (hs : S.Nonempty) :
    ∃ x, a x ∈ S := by
  have hl : 0 < (S.ncard : ℝ) / Nat.card G := by
    have : Nonempty G := hs.to_subtype.map Subtype.val
    have : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hs
    exact div_pos (by exact_mod_cast this) (by exact_mod_cast (Nat.card_pos (α := G)))
  by_contra! hn
  have he : a ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem hn
  unfold HasProportion at hS
  obtain ⟨s, hpos⟩ := (hS.eventually (lt_mem_nhds hl)).exists
  simp only [proportion, he, Set.mem_empty_iff_false, not_false_eq_true, Set.indicator_of_notMem,
      tsum_zero, zero_div, lt_self_iff_false] at hpos

end ArithmeticDensity
