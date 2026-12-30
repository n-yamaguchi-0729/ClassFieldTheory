/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorPoint
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCurve
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOrder

/-! # Local multiplicity of a divisor in the ambient cycle map -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open EtaleFundamentalGroups

variable [IsIntegral X] {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsDominant p] [IsPreimmersion p]

open MilnorSupport

variable [IsNoetherian X] [IsNormal X] [JacobsonSpace X] (hd : height (genericPoint X) = 1)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    {U : X.Opens} (I : Modulus U) (x : closedPoints U.toScheme)
    (a : Additive Kˣ) (D : globalDivisors p I.val)

local notation "y" => Scheme.Hom.onClosedPoints (Scheme.Opens.ι U) x
local notation "F" => divisorSheaf p I.val
local notation "P" => scalarDivisor p I.val (baseObject X)
local notation "M" => relativeMilnor I.val 1

open scoped DirectSum in
open Classical in
theorem divisorBoundary_interior
    (hs : ∀ z : X, z ≠ (y).val → AgreeAtPoint F z D 0)
    (hx : AgreeAtPoint F (y).val D (P a)) :
    divisorBoundary p I.val D =
      X.ord ((genericFieldSourceRingEquiv p).symm a.toMul.val) (y).val •
        interiorCycle (curvePointDegree hd) I (ZeroCycle.point x) := by
  have hu : genericPoint X ∈ U := (genericPoint_specializes x.val.val).mem_open U.isOpen
    x.val.property
  have hi := (isModulus_iff U _).mp I.property _ hu
  let b := symbolOfScalar p a
  let c := curveRelativeDifferential hd hi 1 b (y)
  let r := interiorPointEquiv I x 1 c
  have he : curvePointDegree hd x r =
      X.ord ((genericFieldSourceRingEquiv p).symm a.toMul.val) (y).val := by
    let := dvr_closedPoint hd (y)
    have e : RingMilnor.unitsEquiv X.functionField b =
        (Units.mapEquiv (genericFieldSourceRingEquiv p).toMulEquiv).toAdditive.symm a :=
      (RingMilnor.unitsEquiv _).apply_symm_apply _
    refine (curvePointDegree_differential hd I hi x b).trans
      ((intEquiv_stalkResidue (y).val b).trans ?_)
    rw [e]
    rfl
  rw [divisorBoundary_point p I.val hi hd (y) a D hs hx, ← he, ← map_zsmul,
    interiorCycle, AddMonoidHom.comp_apply, interiorCycleLift_smul]
  exact congrArg (fun b => localToGlobal M 1
    (DirectSum.of (fun z : closedPoints X => PointH M z.val 1) (y) b))
    ((interiorPointEquiv I x 1).symm_apply_apply c).symm

end HigherDimensionalClassFieldTheory.KatoSaito
