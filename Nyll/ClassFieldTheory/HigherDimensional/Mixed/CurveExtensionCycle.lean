/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionDepth
public import Nyll.SchemeTheory.Nisnevich.CurvePrincipalCycle

/-! # The principal cycle of a completed curve in the ambient open

The projection formula compares the cycle on the possibly singular
closure with the pushforward of the principal cycle of the normalization.
Restriction then discards exactly the added points at infinity. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q] [LocallyOfFiniteType q]
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}
    (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

open Stacks.Chow Order Scheme.Nisnevich.MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

open RingMilnor Puncture

local notation "c" => curvePoint q C r
local notation "g" => curveProjection q C r
local notation "hg" => curveProjection_isBirational q C r
local notation "W" => Scheme.Hom.opensRange r.embedding

attribute [local instance] open_cycle_jacobson

omit [IsSeparated q] [LocallyOfFiniteType q] in
theorem normalized_jacobson {Z : Scheme.{u}} {t : Z ⟶ Spec (.of (ULift.{u} ℤ))}
    (D : ClosedCurve t) : JacobsonSpace D.normalized :=
  D.base.arithmetic_jacobson

attribute [local instance] normalized_jacobson

private theorem restrictCycle_push_toOpen {Y : Scheme.{u}}
    [JacobsonSpace X] [JacobsonSpace Y] (i : Y ⟶ X) [LocallyOfFiniteType i]
    (V : Y.Opens) (hv : i ⁻¹ᵁ U = V) (t : V.toScheme ⟶ U.toScheme)
    [LocallyOfFiniteType t] (ht : t ≫ U.ι = V.ι ≫ i) (a : ZeroCycle Y) :
    restrictCycle U (ZeroCycle.push i a) = ZeroCycle.push t (restrictCycle V a) := by
  subst V
  have he : t = i ∣_ U := (cancel_mono U.ι).mp (ht.trans (morphismRestrict_ι i U).symm)
  subst t
  exact restrictCycle_push U i a

variable [IsNoetherian X] [JacobsonSpace X]

local notation "Z" => integralComponentAt (Subtype.val (curvePoint q C r))
local notation "j" => Scheme.Hom.isoOpensRange r.embedding

theorem curvePrincipalCycle_eq_push (b : K (X.residueField (c).val) 1) :
    curvePrincipalCycle (c) (curveFunction (c).val b) =
      ZeroCycle.push ((g) ≫ (Z).subschemeι)
        (milnorOrderCycle r.completion (curveFunctionEquiv q C r b)) := by
  have : IsNoetherian (Z).subscheme := LocallyOfFiniteType.isNoetherian (Z).subschemeι
  have := LocallyOfFiniteType.jacobsonSpace (Z).subschemeι
  have hd := (height_genericPoint_integralComponent (c).val).trans (c).property
  rw [ZeroCycle.push_comp, AddMonoidHom.comp_apply, curveFunctionEquiv_map,
    push_milnorOrderCycle (g) hd r.completion_height _ (hg)]
  rfl

theorem restrictCurvePrincipalCycle (a : K r.completion.functionField 1) :
    restrictCycle U
      (curvePrincipalCycle (c) (curveFunction (c).val ((curveFunctionEquiv q C r).symm a))) =
      ZeroCycle.push C.inclusion (ZeroCycle.push (j).inv
        (restrictCycle W (milnorOrderCycle r.completion a))) := by
  rw [curvePrincipalCycle_eq_push, AddEquiv.apply_symm_apply,
    ← AddMonoidHom.comp_apply (ZeroCycle.push C.inclusion), ← ZeroCycle.push_comp]
  apply restrictCycle_push_toOpen
  · rw [curveProjection_subschemeι, r.preimage_open]
  · have hj : (j).inv ≫ r.embedding = (W).ι :=
      (Iso.inv_comp_eq (j)).mpr (Scheme.Hom.isoOpensRange_hom_ι r.embedding).symm
    rw [curveProjection_subschemeι, Category.assoc, ← r.embedding_extension, ← Category.assoc, hj]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
