/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.LocalGeometry.SmoothDepthDimension
import Mathlib.Topology.JacobsonSpace
import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.ExtendFiniteEtale
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularPurity

/-! # Extending finite étale covers across finitely many points -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

/-- On a smooth integral variety of dimension at least two, every finite
étale cover of the complement of a finite closed set extends to the variety.
The points of the complement are closed by the Jacobson property and their
local rings are regular of dimension at least two. -/
theorem pullback_essSurj_of_smooth_finite_complement
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [Smooth f] [QuasiCompact f]
    (hdim : 2 ≤ topologicalKrullDim X) (U : X.Opens)
    (hfin : {x : X | x ∉ U}.Finite) : (pullback U.ι).EssSurj := by
  have : IsNoetherian X := LocallyOfFiniteType.isNoetherian f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have h : (finiteEtaleBaseChange U.ι).EssSurj := by
    apply essSurj_finiteEtaleBaseChange_of_hasPurity
    intro x hx
    rw [Scheme.Opens.opensRange_ι] at hx
    have hx' : IsClosed ({x} : Set X) := by
      let C := {x : X | x ∉ U}
      have hc : IsClosed C := U.isOpen.isClosed_compl
      have : Finite C := hfin
      have : JacobsonSpace C := JacobsonSpace.of_isClosedEmbedding hc.isClosedEmbedding_subtypeVal
      let y : C := ⟨x, hx⟩
      have hy : y ∈ closedPoints C := mem_closedPoints_iff.mpr isClosed_singleton
      rw [← hc.isClosedEmbedding_subtypeVal.preimage_closedPoints] at hy
      exact hy
    have := isRegularLocalRing_stalk_of_smooth_over_field f x
    exact hasPurity_of_isRegularLocalRing _ (two_le_ringKrullDim_stalk_of_isClosed f hdim x hx')
  change ((equivStacks X).functor ⋙ finiteEtaleBaseChange U.ι ⋙
    (equivStacks U.toScheme).inverse).EssSurj
  infer_instance

end AlgebraicGeometry.FiniteEtale
