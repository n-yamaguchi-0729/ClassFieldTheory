/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeApproximation

/-! # Integral approximation with a finite kernel on the target -/

public section

universe u v

namespace ClassFormation

variable {A : Type u} [Group A] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (d : A →* Multiplicative ℤ)
    (f : A →* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))

include hδ in
/-- If the kernel of the profinite degree is finite, approximation in
one finite quotient suffices to recover a prescribed integral-degree element.
The degree kernel in the source may be infinite. -/
theorem integral_degree_fiber_of_finite_target_ker [Finite δ.toMonoidHom.ker]
    {t : A} (ht : 0 < (d t).toAdd) {x : G} (hx : x ∈ closure (Set.range f))
    (n : ℤ) (hn : (δ x).toAdd = (n : ZHat)) :
    ∃ a, (d a).toAdd = n ∧ f a = x := by
  let B := (δ.toMonoidHom.ker : Set G) \ {1}
  have hb : B.Finite := (Set.toFinite (δ.toMonoidHom.ker : Set G)).sdiff
  have he : (1 : G) ∈ Bᶜ := fun h ↦ h.2 rfl
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hb.isClosed.isOpen_compl he
  obtain ⟨a, ha, hax⟩ := exists_degree_representative d f δ hδ ht U hx n hn
  have h : δ (f a) = δ x := Multiplicative.ext <|
    (hδ a).trans ((congrArg (fun i : ℤ ↦ (i : ZHat)) ha).trans hn.symm)
  have hz : x⁻¹ * f a ∈ δ.toMonoidHom.ker := by
    change δ (x⁻¹ * f a) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hx' : x⁻¹ * f a = 1 := by
    by_contra hne
    exact hU hax ⟨hz, hne⟩
  exact ⟨a, ha, (inv_mul_eq_one.mp hx').symm⟩

end ClassFormation
