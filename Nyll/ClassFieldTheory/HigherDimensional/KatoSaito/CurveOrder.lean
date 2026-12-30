/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveGerms
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorInterior
public import Nyll.AlgebraicCurves.Models.ZeroCycles.Order
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # The order of a rational function after changing the generic field -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j]

local notation "E" => openSourcePlaceEquiv d j
local notation "K" => T.functionField
local notation "η" => T.fromSpecStalk (genericPoint T) ≫ j
local notation "V" => j.opensRange

include d in
omit [IsProper d] in
theorem curve_height : Order.height (genericPoint D) = 1 := by
  have h := topologicalKrullDim_eq_of_smoothOfRelativeDimension d 1
  rw [topologicalKrullDim_eq_height_generic, Nat.cast_one] at h
  exact WithBot.coe_injective h

theorem openSourcePlaceEquiv_ord [IsLocallyNoetherian D] (x : closedPoints D) (a : (K)ˣ) :
    let _ : Algebra k K := (baseToFunctionField (j ≫ d)).toAlgebra
    (E x).ord a.val = D.ord ((genericFieldSourceRingEquiv (η)).symm a.val) x.val := by
  intro base
  let _ : Algebra k D.functionField := (baseToFunctionField d).toAlgebra
  let e := genericFieldSourceRingEquiv (η)
  have hp : (η) ≫ d = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    (Category.assoc _ _ _).trans (fromSpecStalk_genericPoint_comp_base (j ≫ d))
  have he := (Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv
    (RingEquiv.refl k) e (genericFieldSourceRingEquiv_baseToFunctionField d (η) hp)).choose_spec.2.1
  have hh : (E x).ord (e (e.symm a.val)) = (closedPointPlace d x).ord (e.symm a.val) :=
    he (closedPointPlace d x) _
  rw [RingEquiv.apply_symm_apply] at hh
  exact hh.trans ((closedPointPlace d x).ord_eq_scheme_ord
    (MilnorSupport.coheight_closedPoint (curve_height d) x) (closedPointStalkValuationEquiv d x)
    (closedPointStalkValuationEquiv_toFunctionField d x)
    (map_ne_zero_iff e.symm e.symm.injective |>.mpr a.ne_zero))

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
