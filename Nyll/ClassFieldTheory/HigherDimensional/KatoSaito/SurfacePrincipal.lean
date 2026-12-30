/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceDivisor
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeDifferential

/-! # Principal relations on interior curves of an arithmetic surface -/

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

open RingMilnor.Surface

variable (c : PointOne X) (hc : c.val ∈ U)

omit [JacobsonSpace X] in
theorem relativeFunction_interior (b : K (X.residueField c.val) 1) :
    letI := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
    relativeFunction hd I c
      ((codimOneInteriorEquiv I.val c.val ((isModulus_iff U _).mp I.property _ hc) 1).symm b) =
        Puncture.curveFunction c.val b := by
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  let E := codimOneInteriorEquiv I.val c.val ((isModulus_iff U _).mp I.property _ hc) 1
  exact congrArg (Puncture.curveFunction c.val) (E.apply_symm_apply b)

variable (hX : IsRegular X)

include hX hc in
/-- A principal divisor vanishes in relative cohomology if the function is
congruent to one on each incident branch over the omitted points. -/
theorem interiorCycle_curvePrincipal (b : K (X.residueField c.val) 1)
    (hb : ∀ (z : closedPoints X) (_ : z.val ∉ U) (hs : c.val ⤳ z.val),
      let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
      t.unitOfPrime t.prime t.point_prime b ∈
        branchPrincipal (I.val.stalkIdeal z.val) t.prime) :
    interiorCycle e I (restrictCycle U
      (curvePrincipalCycle c (Puncture.curveFunction c.val b))) = 0 := by
  classical
  have hi : genericPoint X ∉ I.val.support :=
    (isModulus_iff U _).mp I.property _ ((genericPoint_specializes c.val).mem_open U.isOpen hc)
  have he : c.val ∉ I.val.support := (isModulus_iff U _).mp I.property _ hc
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  let E := codimOneInteriorEquiv I.val c.val he 1
  let a := E.symm b
  rw [interiorCycle_eq_zero_iff]
  refine ⟨DirectSum.of (fun r : PointOne X => PointH F r.val 1) c a, ?_, ?_⟩
  · intro z hz
    by_cases hs : c.val ⤳ z.val
    · let := ((isRegular_iff_regular_stalks X).mp hX).2 z.val
      apply Puncture.coniveauDifferential_eq_zero_of_branchPrincipal I.val
        (coheight_closedPoint p hd z) c hs he hi a
      let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
      change t.unitOfPrime t.prime t.point_prime (E (E.symm b)) ∈
        branchPrincipal (I.val.stalkIdeal z.val) t.prime
      rw [AddEquiv.apply_symm_apply]
      exact hb z hz hs
    exact Puncture.coniveauDifferential_nonincident c hs a
  · rw [relativeDivisor_of]
    exact congrArg (fun f => restrictCycle U (curvePrincipalCycle c f))
      (relativeFunction_interior hd I c hc b)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
