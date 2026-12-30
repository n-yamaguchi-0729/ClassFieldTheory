/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNormalDepth

/-! # Vanishing of curve relations on a normal surface -/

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


attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (I : Modulus U)

open MilnorSupport
open scoped DirectSum

local notation "F" => relativeMilnor I.val 2

local notation "δ" => coniveauDifferential F 1

open RingMilnor.Surface

variable (c : PointOne X) (hc : c.val ∈ U)

open IsLocalRing
attribute [local instance] IsNormal.stalk_normal

local notation "e" => pointDegree p hd hU

include hc in
/-- The original surface need only be regular over the open. A single
modulus on the ambient scheme works at every omitted point of this curve. -/
theorem exists_interiorCycle_curvePrincipal :
    ∃ J : Modulus U, ∀ b : K (X.residueField c.val) 1,
      (∀ (z : closedPoints X) (_ : z.val ∈ J.val.support) (hs : c.val ⤳ z.val),
        let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
        t.unitOfPrime t.prime t.point_prime b ∈
          branchPrincipal (J.val.stalkIdeal z.val) t.prime) →
        interiorCycle e I (restrictCycle U
          (curvePrincipalCycle c (Puncture.curveFunction c.val b))) = 0 := by
  obtain ⟨J, hJ, h⟩ := exists_differential_depth p hd I c hc
  refine ⟨J, fun b hb => (interiorCycle_eq_zero_iff p hd hU I _).mpr ?_⟩
  refine ⟨curveTerm hd I c hc b, fun z hz => ?_, ?_⟩
  · by_cases hs : c.val ⤳ z.val
    · exact h z hz hs b (hb z (by rw [hJ]; exact hz) hs)
    exact differential_curveTerm_nonincident hd I c hc z hs b
  rw [relativeDivisor_curveTerm]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
