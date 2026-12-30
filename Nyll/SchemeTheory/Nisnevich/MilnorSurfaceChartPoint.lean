/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts
public import Nyll.SchemeTheory.Nisnevich.PointExcision
public import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs

import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.PolynomialGeometry

/-! # The point of a compactified Nisnevich chart

A point of the chart above a closed regular point stays closed and
regular on the compactification. The finite map is étale at that
point and induces an isomorphism of residue fields there.
-/

public section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open MilnorSupport

variable {X Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ X)
    (f : Y ⟶ X) [Etale f] (e : i ≫ g = f) (y : Y)

include e in
theorem chart_etaleAt : EtaleAt g (i y) := by
  apply etaleAt_of_open_precomp i g y
  rw [e]
  exact (etale_iff_forall_etaleAt _).mp inferInstance y

include e in
omit [Etale f] [IsOpenImmersion i] in
theorem chart_over : g (i y) = f y := congrArg (fun k : Y ⟶ X => k y) e

include e in
omit [Etale f] [IsOpenImmersion i] in
theorem chart_closed [LocallyQuasiFinite g] (hx : f y ∈ closedPoints X) :
    i y ∈ closedPoints Z := by
  apply g.preimage_closedPoints_subset_closedPoints
  exact show g (i y) ∈ closedPoints X from (chart_over i g f e y).symm ▸ hx

include e in
omit [Etale f] in
theorem chart_residue_iso (c : PointExcision f (f y) y) :
    IsIso (g.residueFieldMap (i y)) := by
  subst f
  have h : IsIso ((i ≫ g).residueFieldMap y) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (residue_bijective_of_unique _ c.over c.unique)
  rw [residueFieldMap_comp] at h
  let : IsIso (g.residueFieldMap (i y) ≫ i.residueFieldMap y) := h
  exact IsIso.of_isIso_comp_right _ (i.residueFieldMap y)

theorem chart_stalk_regular [IsLocallyNoetherian Y]
    [IsRegularLocalRing (X.presheaf.stalk (f y))] :
    IsRegularLocalRing (Z.presheaf.stalk (i y)) := by
  have := stalk_regular f y
  exact IsRegularLocalRing.of_ringEquiv (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.symm

theorem chart_coheight (hd : coheight y = 2) : coheight (i y) = 2 :=
  (coheight_eq_of_etale i y).trans hd

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
