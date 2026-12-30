/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-! # Finite degree fibres and approximation with prescribed degree -/

public section

universe u v

namespace ClassFormation

variable {A : Type u} [Group A] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (d : A →* Multiplicative ℤ)
    (f : A →* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))

/-- Each fixed integral degree is a translate of the kernel when nonempty. -/
theorem finite_degree_fiber [Finite d.ker] (n : ℤ) :
    Set.Finite {a : A | (d a).toAdd = n} := by
  classical
  by_cases h : ∃ b, (d b).toAdd = n
  · obtain ⟨b, hb⟩ := h
    refine (Set.finite_range fun a : d.ker ↦ a.val * b).subset ?_
    intro a ha
    have hab : d a = d b := Multiplicative.ext ((show (d a).toAdd = n from ha).trans hb.symm)
    refine ⟨⟨a / b, MonoidHom.mem_ker.mpr ?_⟩, div_mul_cancel _ _⟩
    rw [map_div, hab, div_self']
  · exact Set.finite_empty.subset fun a ha ↦ (h ⟨a, ha⟩).elim

include hδ in
/-- Correct the degree of an approximation without changing its prescribed
finite quotient. The modulus is the quotient order times a positive degree. -/
theorem exists_degree_representative {t : A} (ht : 0 < (d t).toAdd)
    (U : OpenNormalSubgroup G) {x : G} (hx : x ∈ closure (Set.range f))
    (n : ℤ) (hn : (δ x).toAdd = (n : ZHat)) :
    ∃ a, (d a).toAdd = n ∧ x⁻¹ * f a ∈ U := by
  let r := (d t).toAdd.toNat
  let q := QuotientGroup.mk' (U : Subgroup G)
  let m := Nat.card (G ⧸ (U : Subgroup G))
  have hm : 0 < m := Nat.card_pos
  let c := r * m
  have hc : 0 < c := Nat.mul_pos (show 0 < r by omega) hm
  let red : G → ZMod c := fun g ↦ zHatReduction c hc (δ g).toAdd
  have hred : Continuous red := (zHatReduction c hc).continuous_toFun.comp
    (continuous_toAdd.comp δ.continuous)
  let V := {g : G | x⁻¹ * g ∈ U} ∩ red ⁻¹' {(n : ZMod c)}
  have ho : IsOpen V :=
    (U.isOpen.preimage (continuous_const.mul continuous_id)).inter
      ((isOpen_discrete _).preimage hred)
  have hv : x ∈ V := by
    refine ⟨?_, ?_⟩
    · change x⁻¹ * x ∈ U
      rw [inv_mul_cancel]
      exact U.one_mem
    change zHatReduction c hc (δ x).toAdd = _
    rw [hn, zHatReduction_intCast]
  obtain ⟨_, ⟨ha, he⟩, a, rfl⟩ := mem_closure_iff.mp hx V ho hv
  have hdiv : (c : ℤ) ∣ (d a).toAdd - n := by
    change zHatReduction c hc (δ (f a)).toAdd = _ at he
    rw [hδ, zHatReduction_intCast] at he
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he, sub_self]
  obtain ⟨b, hb⟩ := hdiv
  refine ⟨a / (t ^ m) ^ b, ?_, ?_⟩
  · rw [map_div, map_zpow, map_pow]
    change (d a).toAdd - b • (m • (d t).toAdd) = n
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', hb, zsmul_eq_mul, nsmul_eq_mul]
    dsimp only [c, r]
    rw [Nat.cast_mul, Int.toNat_of_nonneg ht.le, Int.cast_id]
    ring
  · have hq : q (f t) ^ m = 1 := pow_card_eq_one'
    apply (QuotientGroup.eq_one_iff (N := (U : Subgroup G)) _).mp
    change q (x⁻¹ * f _) = 1
    rw [map_div, map_zpow, map_pow, ← mul_div_assoc, map_div, map_zpow, map_pow,
      hq, one_zpow, div_one]
    exact (QuotientGroup.eq_one_iff _).mpr ha

end ClassFormation
