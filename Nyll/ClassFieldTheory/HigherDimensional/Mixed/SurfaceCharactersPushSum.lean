/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPushFibre

/-! # Finite transfer of the curve local symbols

Approximate a function simultaneously at all the points over the
chosen boundary point and by one elsewhere. Its norm computes the
single local symbol on the image curve. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (I : Modulus U)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)

variable (c : PointOne Y) (hu : f c.val ∈ U) (hc : coheight c.val = 1)
    (hd : coheight (f c.val) = 1)

local notation "d" => curveImagePoint f c
local notation "W" => integralComponentAt c.val
local notation "Z" => integralComponentAt (f c.val)

variable (x : closedPoints X) (hx : x.val ∉ U) (hs : f c.val ⤳ x.val)

local notation "ι" => Scheme.IdealSheafData.subschemeι (integralComponentAt (f c.val))
local notation "κ" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)
local notation "A" => pullModulus f I

local notation "L" y:max => curveLocalSymbol qY pY c hu hc (A) (Subtype.val y)
  (And.left (Subtype.property y)) (And.right (Subtype.property y))

local notation "N" => curveFunctionNorm f c
local notation "D" => curveLocalSymbol q p (d) hu hd I x hx hs

include qY in
theorem curveLocalSymbol_norm_of_fibre (a b : K (Y.residueField c.val) 1)
    (h₁ : ∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val = x.val →
      b - a ∈ curveBranchUnits c hc (A) y)
    (h₂ : ∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val ≠ x.val →
      b ∈ curveBranchUnits c hc (A) y) :
    (D) ((N) a) = -curvePrincipalClass q p (d) I ((N) b) := by
  let z : CurveBoundary U (d) := ⟨x, hx, hs⟩
  have hz : (D) ((N) b) = (D) ((N) a) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact curveLocalSymbol_norm_eq_zero q p f qY I c hu hc hd x hx hs _ h₁
  have ho (t : CurveBoundary U (d)) (ht : t ≠ z) :
      curveLocalSymbol q p (d) hu hd I t.val t.property.1 t.property.2 ((N) b) = 0 := by
    apply curveLocalSymbol_norm_eq_zero q p f qY I c hu hc hd _ _ _
    intro y hy
    exact h₂ y (fun he => ht (Subtype.ext (Subtype.ext (hy.symm.trans he))))
  have h := finsum_curveLocalSymbol q p (d) hu hd I ((N) b)
  rw [finsum_eq_single _ z ho] at h
  exact hz.symm.trans h

theorem finsum_modulusPush_curveLocalSymbol (a : K (Y.residueField c.val) 1) :
    (∑ᶠ y : CurveImageFibre f c x, modulusPush q p f qY pY I
      (curveLocalSymbol qY pY c hu hc (A) y.val (curveImageFibre_outside f c x hx y)
        y.property.2 a)) =
      curveLocalSymbol q p (d) hu hd I x hx hs (curveFunctionNorm f c a) := by
  obtain ⟨b, h₁, h₂⟩ := exists_curveFunction_on_fibre f qY I c hu hc x a
  have := curveImageFibre_finite f c x
  let := Fintype.ofFinite (CurveImageFibre f c x)
  have h := finsum_curveLocalSymbol_fibre f qY pY I c hu hc x hx a b h₁ h₂
  rw [finsum_eq_sum_of_fintype] at h
  rw [finsum_eq_sum_of_fintype, ← map_sum]
  change modulusPush q p f qY pY I
    (∑ y : CurveImageFibre f c x, (L (curveImageFibrePoint f c x hx y)) a) = _
  rw [h, map_neg, modulusPush_curvePrincipalClass]
  exact (curveLocalSymbol_norm_of_fibre q p f qY I c hu hc hd x hx hs a b h₁ h₂).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
