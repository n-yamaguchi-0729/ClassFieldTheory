/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Nyll.SchemeTheory.Topology.SurfaceBoundary
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-! # Marking points to make finitely many curves dominate a pencil -/

public section

universe u

open CategoryTheory Topology TopologicalSpace

namespace AlgebraicGeometry

/-- Over a closed map every lift of a given point specializes to a lift of
the chosen mark. The first divisor contains all the marks but cannot contain
the lifted point, since it is an integral curve meeting the complement of
the closure of the original point. -/
theorem pencil_marks_lift {P X : Scheme.{u}} (r : P ⟶ X) [Surjective r]
    (hr : IsClosedMap r.base) (D : P.IdealSheafData) [IsIntegral D.subscheme]
    (hd : topologicalKrullDim D.subscheme = 1)
    {T : Set X} (hD : ∀ x : P, r x ∈ T → x ∈ Set.range D.subschemeι)
    {η : P} (h₁ : ∃ x ∈ T, r η ⤳ x) (h₂ : ∃ y ∈ T, ¬ r η ⤳ y)
    (hn : ¬ IsClosed ({r η} : Set X)) :
    η ∉ D.support ∧ ∃ x : P, η ⤳ x ∧ r x ∈ T := by
  constructor
  · intro hη
    rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι] at hη
    obtain ⟨z, rfl⟩ := hη
    have hz : z = genericPoint D.subscheme := by
      by_contra h
      have hc := Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint
        D.subscheme hd h
      apply hn
      rw [← Set.image_singleton, ← Set.image_singleton]
      exact hr _ (D.subschemeι.isClosedMap _ hc)
    obtain ⟨y, hy, hny⟩ := h₂
    obtain ⟨y', rfl⟩ := r.surjective y
    obtain ⟨z', rfl⟩ := hD y' hy
    apply hny
    rw [hz]
    exact (genericPoint_specializes z').map (D.subschemeι ≫ r).continuous
  · obtain ⟨x, hx, hs⟩ := h₁
    obtain ⟨x', hx', rfl⟩ := hr.specializingMap.closure_singleton_subset η hs.mem_closure
    exact ⟨x', specializes_iff_mem_closure.mpr hx', hx⟩

end AlgebraicGeometry
