/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Topology.JacobsonSpace

/-! # Lifting closed points along locally quasi-finite morphisms -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- Every point over a closed point is closed when the morphism is locally
quasi-finite, since the corresponding fibre is discrete and closed. -/
theorem Scheme.Hom.preimage_closedPoints_subset_closedPoints
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] :
    f ⁻¹' closedPoints Y ⊆ closedPoints X := by
  intro x hx
  let C := f ⁻¹' {f x}
  have hc : IsClosed C := (show IsClosed ({f x} : Set Y) from hx).preimage f.continuous
  have : DiscreteTopology C := (f.isDiscrete_preimage_singleton (f x)).to_subtype
  let z : C := ⟨x, rfl⟩
  have hz : z ∈ closedPoints C := mem_closedPoints_iff.mpr isClosed_singleton
  rw [← hc.isClosedEmbedding_subtypeVal.preimage_closedPoints] at hz
  exact hz

end AlgebraicGeometry
