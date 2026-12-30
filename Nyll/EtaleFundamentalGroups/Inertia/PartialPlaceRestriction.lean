/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction

/-! # Place restriction for morphisms of partial smooth models -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

/-- A square of generic sources computes restriction at each closed
point that maps to a closed point. The morphism of partial models
need not be finite or surjective. -/
theorem closedPointSourcePlace_restrict
    {k F L : Type u} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]
    [Algebra F L] [IsScalarTower k F L] [Algebra.IsIntegral F L]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
    (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY]
    (pX : Spec (.of F) ⟶ X) [IsDominant pX] [IsPreimmersion pX]
    (hpX : pX ≫ cX = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (pY : Spec (.of L) ⟶ Y) [IsDominant pY] [IsPreimmersion pY]
    (hpY : pY ≫ cY = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (f : Y ⟶ X) (hsource : pY ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫ pX)
    (y : closedPoints Y) (x : closedPoints X) (h : f y.val = x.val) :
    (closedPointSourcePlace cY pY hpY y).restrict F = closedPointSourcePlace cX pX hpX x := by
  rcases x with ⟨x, hx⟩
  change f y.val = x at h
  subst x
  let : Algebra (X.presheaf.stalk (f y.val)) F := genericFieldSourceStalkAlgebra pX (f y.val)
  let : Algebra (Y.presheaf.stalk y.val) L := genericFieldSourceStalkAlgebra pY y.val
  apply Place.restrict_eq_of_forall_mem
  intro a ha
  have ha' : a ∈ (algebraMap (X.presheaf.stalk (f y.val)) F).range := by
    rw [closedPointSourcePlace_range cX pX hpX ⟨_, hx⟩]
    exact ha
  obtain ⟨b, rfl⟩ := ha'
  change algebraMap F L (algebraMap (X.presheaf.stalk (f y.val)) F b) ∈
    (closedPointSourcePlace cY pY hpY y).toValuationSubring.toSubring
  rw [← closedPointSourcePlace_range cY pY hpY y]
  exact ⟨(f.stalkMap y.val).hom b,
    RingHom.congr_fun (genericFieldSourceStalkMap_comp pX pY f hsource y.val) b⟩

end EtaleFundamentalGroups.Inertia
