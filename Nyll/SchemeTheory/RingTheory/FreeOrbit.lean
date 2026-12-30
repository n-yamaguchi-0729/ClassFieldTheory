/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Finite actions with free geometric fibres -/

@[expose] public section

noncomputable section

namespace MulSemiringAction

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

/-- Differences witnessing freeness even after arbitrary residue
extensions. -/
def HasUnitDifferences (G R : Type*) [Group G] [CommRing R] [MulSemiringAction G R] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ b : R, IsUnit (g • b - b)

variable (h : HasUnitDifferences G R)

include h

theorem HasUnitDifferences.eq_one_of_fixed {L : Type*} [Field L] (x : R →+* L)
    (g : G) (hg : ∀ a, x (g • a) = x a) : g = 1 := by
  by_contra hne
  obtain ⟨b, hb⟩ := h g hne
  have hn := (hb.map x).ne_zero
  rw [map_sub, hg, sub_self] at hn
  exact hn rfl

/-- Two geometric points with the same restriction to the invariant
subring are translates. Linear independence of multiplicative characters
separates the orbit sums, including in residue characteristic dividing
the group order. -/
theorem HasUnitDifferences.exists_translate [Finite G] {L : Type*} [Field L]
    (x y : R →+* L) (he : ∀ b : FixedPoints.subring R G, x b.val = y b.val) :
    ∃ g : G, ∀ a : R, x a = y (g • a) := by
  classical
  let _ := Fintype.ofFinite G
  let v (f : R →+* L) (g : G) := (f.comp (MulSemiringAction.toRingHom G R g)).toMonoidHom
  let w (f : R →* L) : R → L := f
  have hsum : ∑ g : G, w (v x g) = ∑ g : G, w (v y g) := by
    funext a
    have hm : ∑ g : G, g • a ∈ FixedPoints.subring R G := by
      intro b
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun g ↦ (mul_smul b g a).symm
    have he' : x (∑ g : G, g • a) = y (∑ g : G, g • a) := he ⟨_, hm⟩
    rw [map_sum, map_sum] at he'
    simp only [Finset.sum_apply]
    exact he'
  by_contra! hn
  let M := Submodule.span L (w '' {x.toMonoidHom}ᶜ)
  have hy : ∑ g : G, w (v y g) ∈ M := by
    refine M.sum_mem fun g _ ↦ Submodule.subset_span ⟨v y g, ?_, rfl⟩
    intro hg
    obtain ⟨a, ha⟩ := hn g
    exact ha (DFunLike.congr_fun (show v y g = x.toMonoidHom from hg).symm a)
  have hx : ∑ g ∈ Finset.univ.erase (1 : G), w (v x g) ∈ M := by
    refine M.sum_mem fun g hg ↦ Submodule.subset_span ⟨v x g, ?_, rfl⟩
    intro he'
    exact Finset.ne_of_mem_erase hg (h.eq_one_of_fixed x g fun a ↦
      DFunLike.congr_fun (show v x g = x.toMonoidHom from he') a)
  rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))] at hy
  have h1 : v x 1 = x.toMonoidHom := by
    ext a
    exact congrArg x (one_smul G a)
  rw [h1] at hy
  exact (linearIndependent_monoidHom R L).notMem_span x.toMonoidHom
    ((M.add_mem_iff_left hx).mp hy)

end MulSemiringAction
