/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.StalkRadical
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.BoundaryRoots
import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed

/-! # From roots of section equations to roots of parameters on the fibres -/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace EtaleFundamentalGroups.Inertia

variable {S X A D C V : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] (j : A ⟶ X)
    {K : Type u} [Field K] {w : Spec (.of K) ⟶ S}
    (q : D ⟶ Spec (.of K)) [IsIntegral D] [SmoothOfRelativeDimension 1 q]
    (b : D ⟶ X) (sq : IsPullback b q f w)
    {k : Type u} [Field k] (c : C ⟶ Spec (.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (i : C ⟶ D) [IsProper i] (l : V ⟶ C) [IsOpenImmersion l] [Nonempty V]

include c q sq in
/-- In a morphism of proper smooth curves over a point of the base,
a root obtained on an open chart gives a root in every local ring
above the marked boundary. -/
theorem parameter_root_of_boundary_roots {n : ℕ} (hn : 0 < n)
    (h : BoundaryRoots f j (l ≫ i ≫ b) n)
    (y : closedPoints C) (hy : b (i y.val) ∉ Set.range j) :
    HasParameterRoot i y.val n := by
  have he (x : D) : f (b x) = w (q x) := congrArg (fun u => u x) sq.w
  have hm : f (b (i y.val)) ∈ Set.range ((l ≫ i ≫ b) ≫ f) := by
    refine ⟨Classical.arbitrary V, ?_⟩
    simp only [Scheme.Hom.comp_apply, he]
    exact congrArg w (Subsingleton.elim _ _)
  obtain ⟨σ, U, t, hs, hx, hu, ht, hr⟩ := h _ hy hm
  have hcl : IsClosed ({i y.val} : Set D) := by
    simpa only [Set.image_singleton] using
      i.isClosedMap {y.val} (mem_closedPoints_iff.mp y.property)
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed q _ hcl
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c _
    (mem_closedPoints_iff.mp y.property)
  refine ⟨b.stalkMap (i y.val) (X.presheaf.germ U _ hu t),
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
      (Scheme.Hom.section_parameter_on_fibre f σ hs sq hx ht), ?_⟩
  have hr' := hr.stalk l (i ≫ b) hn y.val hu
  rw [Scheme.Hom.stalkMap_comp] at hr'
  exact hr'

end EtaleFundamentalGroups.Inertia
