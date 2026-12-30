/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Properties
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! # Fibres of a nonconstant morphism from a curve -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- For a nonconstant finite type map from an integral curve, the
fibres over closed points are proper closed subsets of the curve.
A fibre over a nonclosed point can contain only the generic point. -/
theorem Scheme.Hom.locallyQuasiFinite_of_nonconstant_curve
    {X Y : Scheme.{u}} [IsIntegral X] [NoetherianSpace X] [JacobsonSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hd : topologicalKrullDim X ≤ 1)
    (hn : ¬ (Set.range f).Subsingleton) : LocallyQuasiFinite f := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases h : IsClosed ({y} : Set Y)
  · apply Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ hd (h.preimage f.continuous)
    intro he
    have ht (x : X) : f x = y := show x ∈ f ⁻¹' {y} from he.symm ▸ Set.mem_univ x
    exact hn (by rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩; exact (ht x).trans (ht z).symm)
  · refine (Set.finite_singleton (genericPoint X)).subset fun x hx => ?_
    by_contra he
    have hc : closure ({x} : Set X) ≠ Set.univ :=
      fun e => he ((isGenericPoint_def.mpr e).eq (genericPoint_spec X))
    have hx' : x ∈ closedPoints X :=
      Stacks.Topology.Dimension.isClosed_singleton_of_mem_of_ne_univ hd
        isClosed_closure hc (subset_closure (Set.mem_singleton _))
    exact h ((show f x = y from hx) ▸ f.closedPoints_subset_preimage_closedPoints hx')

end AlgebraicGeometry
