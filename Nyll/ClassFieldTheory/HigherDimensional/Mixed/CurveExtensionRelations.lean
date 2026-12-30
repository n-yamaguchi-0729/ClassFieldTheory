/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionCycle

/-! # Principal relations on a completed curve

For a fixed curve, one boundary power ensures that every cycle in
the kernel comes from a rational function satisfying the required
congruences on all singular branches of the closure. -/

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

open RingMilnor.Surface

attribute [local instance] open_cycle_jacobson normalized_jacobson

local notation "j" => Scheme.Hom.isoOpensRange r.embedding

variable [IsNoetherian X] [JacobsonSpace X]

theorem exists_curve_relation (I : Modulus U) (hc : coheight (c).val = 1) :
    ∃ n : ℕ, ∀ z ∈ (r.cycleMap (boundaryPower U n)).ker,
      ∃ b : K (X.residueField (c).val) 1,
        restrictCycle U (curvePrincipalCycle (c) (curveFunction (c).val b)) =
          ZeroCycle.push C.inclusion z ∧
        ∀ (x : closedPoints X) (_ : x.val ∈ I.val.support) (hs : (c).val ⤳ x.val),
          let t : Branch x.val := ⟨(c).val, hs, hc⟩
          t.unitOfPrime t.prime t.point_prime b ∈
            branchPrincipal (I.val.stalkIdeal x.val) t.prime := by
  obtain ⟨n, h⟩ := exists_curve_branch_depth q C r I hc
  refine ⟨n, fun z hz => ?_⟩
  rw [cycleMap_ker_eq_openPrincipal] at hz
  obtain ⟨a, ha, he⟩ := hz
  refine ⟨(curveFunctionEquiv q C r).symm a, ?_, h a ha⟩
  change restrictCycle W (milnorOrderCycle r.completion a) = ZeroCycle.push (j).hom z at he
  rw [restrictCurvePrincipalCycle, he, ← AddMonoidHom.comp_apply (ZeroCycle.push (j).inv),
    ← ZeroCycle.push_comp]
  simp only [Iso.hom_inv_id, ZeroCycle.push_id, AddMonoidHom.id_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
