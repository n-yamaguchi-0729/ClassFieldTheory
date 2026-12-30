/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePrincipal
public import Nyll.SchemeTheory.Nisnevich.PunctureCurveFamily

/-! # Lifting a rational function to an interior summand of the Cousin complex -/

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

open Classical in
/-- A single function in curve degree. -/
def curveTerm : K (X.residueField c.val) 1 →+ B :=
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  (DirectSum.of (fun r : PointOne X => PointH F r.val 1) c).comp
    (codimOneInteriorEquiv I.val c.val
      ((isModulus_iff U _).mp I.property _ hc) 1).symm.toAddMonoidHom

theorem relativeDivisor_curveTerm (a : K (X.residueField c.val) 1) :
    relativeDivisor hd I (curveTerm hd I c hc a) =
      curvePrincipalCycle c (Puncture.curveFunction c.val a) := by
  classical
  rw [curveTerm, AddMonoidHom.comp_apply, relativeDivisor_of]
  exact congrArg (curvePrincipalCycle c) (relativeFunction_interior hd I c hc a)

variable (z : closedPoints X)

attribute [local instance] IsNormal.stalk_normal IsRegularLocalRing.uniqueFactorizationMonoid
omit [JacobsonSpace X]

theorem differential_curveTerm_nonincident (h : ¬ c.val ⤳ z.val)
    (a : K (X.residueField c.val) 1) : δ (curveTerm hd I c hc a) z = 0 :=
  Puncture.coniveauDifferential_nonincident c h _

theorem differential_curveTerm (hs : c.val ⤳ z.val) (a : K (X.residueField c.val) 1) :
    let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
    let h := (isModulus_iff U _).mp I.property _ hc
    δ (curveTerm hd I c hc a) z = Puncture.interiorPoint (coheight_closedPoint p hd z) I.val
      (putBranch (I.val.stalkIdeal z.val) ⟨t.prime, (t.mem_support_iff I.val).not.mp h⟩
        (t.unitOfPrime t.prime t.point_prime a)) := by
  classical
  intro t h
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  let E := codimOneInteriorEquiv I.val c.val h 1
  refine (Puncture.coniveauDifferential_interiorPoint I.val
    (coheight_closedPoint p hd z) c hs h (E.symm a)).trans ?_
  exact congrArg (fun b => Puncture.interiorPoint (coheight_closedPoint p hd z) I.val
    (putBranch (I.val.stalkIdeal z.val) ⟨t.prime, (t.mem_support_iff I.val).not.mp h⟩
      (t.unitOfPrime t.prime t.point_prime b))) (E.apply_symm_apply a)

include p in
theorem differential_curveTerm_principal (hs : c.val ⤳ z.val)
    [IsRegularLocalRing (X.presheaf.stalk z.val)]
    (a : K (X.residueField c.val) 1)
    (ha : let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
          t.unitOfPrime t.prime t.point_prime a ∈
            branchPrincipal (I.val.stalkIdeal z.val) t.prime) :
    δ (curveTerm hd I c hc a) z = 0 := by
  have hi : genericPoint X ∉ I.val.support :=
    (isModulus_iff U _).mp I.property _ ((genericPoint_specializes c.val).mem_open U.isOpen hc)
  rw [differential_curveTerm p hd I c hc z hs]
  exact AddMonoidHom.mem_ker.mp (Puncture.interiorPoint_relations
    (coheight_closedPoint p hd z) I.val hi (putBranch_mem_relations _ _ ha))

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
