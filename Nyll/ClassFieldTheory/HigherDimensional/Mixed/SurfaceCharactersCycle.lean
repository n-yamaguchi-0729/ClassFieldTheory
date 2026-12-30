/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersEvaluation
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceAbsolute
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCycle

/-! # The sum of principal cycles on a normal arithmetic surface

At each closed point the orders along the incident curves are the local
orders in the tame reciprocity law for a normal local ring of dimension two.
This gives cancellation on the diagonal even at a singular closed point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

open RingMilnor.Surface

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable [IsIntegral X] [IsNoetherian X] [JacobsonSpace X]
    (hd : topologicalKrullDim X = 2) (I : Modulus U) (hI : I.val.support = U.compl)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "H" => KatoSaito.Surface.coheight_closedPoint q hd

open scoped DirectSum

attribute [local instance] IsNormal.stalk_normal

variable [IsNormal X]

local notation "F" => absolute (symbolsFunctor 2) X
local notation "C" => ⨁ c : PointOne X, PointH F c.val 1
local notation "χ" => surfaceCharacters q p hd I hI

attribute [local instance] Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

open KatoSaito.Surface

open Classical in
/-- Sum the principal cycles of the curve functions in the absolute coniveau complex. -/
def surfacePrincipalCycle : (C) →+ ZeroCycle X :=
  DirectSum.toAddMonoid fun c =>
    (curvePrincipalCycle c).comp (absoluteFunction hd c).toAddMonoidHom

open Classical in
theorem surfacePrincipalCycle_of (c : PointOne X) (a : PointH (F) c.val 1) :
    surfacePrincipalCycle hd (DirectSum.of (fun r : PointOne X => PointH (F) r.val 1) c a) =
      curvePrincipalCycle c (absoluteFunction hd c a) := by
  rw [surfacePrincipalCycle, DirectSum.toAddMonoid_of]
  rfl

theorem restrict_surfacePrincipalCycle_outside (c : PointOne X)
    (hu : c.val ∉ U) (a : PointH (F) c.val 1) :
    restrictCycle U (curvePrincipalCycle c (absoluteFunction hd c a)) = 0 := by
  ext x
  have h : ¬ c.val ⤳ (U.ι.onClosedPoints x).val := fun hs =>
    hu (hs.mem_open U.isOpen x.val.property)
  exact curvePrincipalCycle_nonincident c _ (U.ι.onClosedPoints x) h

variable (x : closedPoints X)

local notation "d" => dim_two_iff.mpr ((H) x)

theorem surfacePrincipalCycle_apply (a : C) :
    surfacePrincipalCycle hd a x =
      RingMilnor.Surface.cycle (d) (residueEquiv ((H) x) (localizeCurves (H) (F) x 1 a)) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, zero_apply, map_zero, map_zero, map_zero]
  | of c b =>
    rw [surfacePrincipalCycle_of, localizeCurves, AddMonoidHom.comp_apply]
    by_cases h : c.val ⤳ x.val
    · let w : Branch x.val := incident ((H) x) c h
      let := w.dvr
      rw [curvePrincipalCycle_incident c _ x h, curveRestriction_of (H) c h,
        branchSum_of, residueEquiv_includeBranch, cycle_single, Branch.unitEquiv_apply]
      exact (w.branchOrder_unitOfPrime (d) w.prime w.point_prime
        (codimOneResidueEquiv c.val 1 b)).symm
    · rw [curvePrincipalCycle_nonincident c _ x h, curveRestriction_nonincident (H) c h,
        map_zero, map_zero, map_zero]
  | add a b ha hb =>
    rw [map_add, add_apply, map_add, map_add, map_add, ha, hb]

theorem surfacePrincipalCycle_diagonal (a : PointH (F) (genericPoint X) 0) :
    surfacePrincipalCycle hd (genericDiagonal (H) (F) a) = 0 := by
  ext x
  rw [surfacePrincipalCycle_apply q hd, localizeCurves_genericDiagonal,
    residueEquiv_supportDiagonal, cycle_residues, zero_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
