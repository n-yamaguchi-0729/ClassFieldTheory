/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeApproximation

/-! # The integral fibres of a profinite degree homomorphism -/

public section

universe u v

namespace ClassFormation

variable {A : Type u} [Group A] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (d : A →* Multiplicative ℤ)
    (f : A →* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))

include hδ in
/-- In the closure of a group with finite degree kernel, taking an integral
fibre of the profinite degree does not add new elements. No degree-one element
and no injectivity of the original homomorphism are required. -/
theorem integral_degree_fiber [Finite d.ker] {t : A} (ht : 0 < (d t).toAdd)
    {x : G} (hx : x ∈ closure (Set.range f)) (n : ℤ)
    (hn : (δ x).toAdd = (n : ZHat)) : ∃ a, (d a).toAdd = n ∧ f a = x := by
  let B := f '' {a : A | (d a).toAdd = n}
  have hc : IsClosed B := ((finite_degree_fiber d n).image f).isClosed
  change x ∈ B
  by_contra h
  have ho : IsOpen ((fun g ↦ x * g) ⁻¹' Bᶜ) :=
    hc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have he : (1 : G) ∈ (fun g ↦ x * g) ⁻¹' Bᶜ := by
    change x * 1 ∉ B
    rwa [mul_one]
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho he
  obtain ⟨a, ha, hax⟩ := exists_degree_representative d f δ hδ ht U hx n hn
  have hnot : x * (x⁻¹ * f a) ∉ B := hU hax
  rw [mul_inv_cancel_left] at hnot
  exact hnot ⟨a, ha, rfl⟩

include hδ in
/-- Integral degree characterizes the image inside the closure. -/
theorem mem_range_iff_integral_degree [Finite d.ker] {t : A} (ht : 0 < (d t).toAdd) (x : G) :
    x ∈ f.range ↔ x ∈ closure (Set.range f) ∧ ∃ n : ℤ, (δ x).toAdd = (n : ZHat) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨subset_closure ⟨a, rfl⟩, (d a).toAdd, hδ a⟩
  · rintro ⟨hx, n, hn⟩
    obtain ⟨a, _, ha⟩ := integral_degree_fiber d f δ hδ ht hx n hn
    exact ⟨a, ha⟩

end ClassFormation
