/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! # Nonconstant morphisms out of an integral curve over a Jacobson base -/

public section

universe u

open TopologicalSpace Stacks.Topology.Dimension

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} [IsIntegral X]

/-- Every nongeneric point of an integral curve is closed. -/
theorem isClosed_singleton_of_ne_genericPoint_of_dim_le_one
    (hd : topologicalKrullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  have h : closure ({x} : Set X) ≠ Set.univ :=
    fun e ↦ hx ((isGenericPoint_def.mpr e).eq (genericPoint_spec X))
  exact isClosed_singleton_of_mem_of_ne_univ hd isClosed_closure h
    (subset_closure (Set.mem_singleton x))

/-- Closed fibres are proper closed subsets, and any other fibre
is contained in the generic point. -/
theorem locallyQuasiFinite_of_dim_le_one [NoetherianSpace X] [JacobsonSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hd : topologicalKrullDim X ≤ 1)
    (hn : ¬ IsClosed ({f (genericPoint X)} : Set Y)) : LocallyQuasiFinite f := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases hy : IsClosed ({y} : Set Y)
  · apply finite_of_isClosed_of_ne_univ hd (hy.preimage f.continuous)
    intro h
    have he : f (genericPoint X) = y :=
      show genericPoint X ∈ f ⁻¹' {y} by rw [h]; trivial
    exact hn (he.symm ▸ hy)
  · apply (Set.finite_singleton (genericPoint X)).subset
    intro x hx
    change f x = y at hx
    by_contra he
    have hx' : IsClosed ({f x} : Set Y) :=
      f.closedPoints_subset_preimage_closedPoints
        (isClosed_singleton_of_ne_genericPoint_of_dim_le_one hd x he)
    exact hy (hx ▸ hx')

end AlgebraicGeometry
