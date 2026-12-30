/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceOrder
public import Nyll.SchemeTheory.Nisnevich.CurvePrincipalChow

/-! # Relative surface relations projected to ordinary divisors -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open CategoryTheory.Limits RingMilnor

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    {U : X.Opens} (hU : IsRegular U.toScheme)

local notation "y" x:max => Scheme.Hom.onClosedPoints (Scheme.Opens.ι U) x
local notation "A" => absolute (symbolsFunctor 2) X

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (I : Modulus U)

open MilnorSupport
open scoped DirectSum

local notation "F" => relativeMilnor I.val 2
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I.val)
local notation "e" => pointDegree p hd hU
local notation "Z" c:max => Scheme.IdealSheafData.subscheme (integralComponentAt (Subtype.val c))

local notation "B" => ⨁ c : PointOne X, PointH F c.val 1
local notation "δ" => coniveauDifferential F 1

open Classical in
/-- The sum of the principal zero-cycles on all curve closures after
forgetting congruence data. The support can include boundary points. -/
def relativeDivisor : (B) →+ ZeroCycle X :=
  DirectSum.toAddMonoid fun c : PointOne X =>
    (curvePrincipalCycle c).comp (relativeFunction hd I c)

open Classical in
theorem relativeDivisor_of (c : PointOne X) (a : PointH F c.val 1) :
    relativeDivisor hd I (DirectSum.of (fun q : PointOne X => PointH F q.val 1) c a) =
      curvePrincipalCycle c (relativeFunction hd I c a) :=
  DirectSum.toAddMonoid_of (fun q : PointOne X =>
    (curvePrincipalCycle q).comp (relativeFunction hd I q)) c a

theorem interiorCoordinate_relativeDivisor (b : B) (x : closedPoints U.toScheme) :
    interiorCoordinate e I x (δ b (y x)) = restrictCycle U (relativeDivisor hd I b) x := by
  classical
  induction b using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DFinsupp.zero_apply, map_zero (relativeDivisor hd I), map_zero (restrictCycle U)]
    exact map_zero (interiorCoordinate e I x)
  | add a b ha hb =>
    rw [map_add, DFinsupp.add_apply, map_add (relativeDivisor hd I), map_add (restrictCycle U),
      add_apply]
    exact (map_add (interiorCoordinate e I x) (δ a (y x)) (δ b (y x))).trans
      (congrArg₂ (· + ·) ha hb)
  | of c a =>
    rw [relativeDivisor_of, restrictCycle_apply]
    by_cases h : c.val ⤳ (y x).val
    · rw [interiorCoordinate_of_incident p hd hU I c a x h, curvePrincipalCycle_incident _ _ _ h]
    · rw [interiorCoordinate_of_nonincident p hd hU I c a x h,
        curvePrincipalCycle_nonincident _ _ _ h]

theorem interiorCycle_eq_zero_iff (a : ZeroCycle U.toScheme) :
    interiorCycle e I a = 0 ↔ ∃ b : B,
      (∀ z : closedPoints X, z.val ∉ U → δ b z = 0) ∧
        restrictCycle U (relativeDivisor hd I b) = a := by
  rw [← AddMonoidHom.mem_ker, mem_interiorCycle_ker_iff (n := 1) hd.le]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact Finsupp.ext fun x => (interiorCoordinate_relativeDivisor p hd hU I b x).symm.trans (h x)
  · intro h x
    exact (interiorCoordinate_relativeDivisor p hd hU I b x).trans (DFunLike.congr_fun h x)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
