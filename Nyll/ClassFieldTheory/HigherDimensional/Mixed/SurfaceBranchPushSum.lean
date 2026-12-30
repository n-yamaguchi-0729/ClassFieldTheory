/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceBranchFibre

/-! # Transfer of the branch sum over a point on the image curve -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (I : Modulus U) (c : PointOne Y) (hu : f c.val ∈ U)
    (hc : coheight c.val = 1) (hd : coheight (f c.val) = 1)
    (A : NormalizedComponent (f c.val)) (B : NormalizedComponent c.val)
    (x : closedPoints X) (hx : x.val ∉ U) (hs : f c.val ⤳ x.val)

local notation "d" => curveImagePoint f c
local notation "L" => pullModulus f I
local notation "P" => modulusPush q p f qY pY I

include hx in
omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y] [IsFinite f] in
theorem normalizedFibre_outside (t : NormalizedFibre f c B x) :
    B.inclusion t.val.val ∉ f ⁻¹ᵁ U :=
  show f (B.inclusion t.val.val) ∉ U from t.property.symm ▸ hx

theorem finsum_push_normalizedFibre (a : K (Y.residueField c.val) 1) :
    (∑ᶠ t : NormalizedFibre f c B x, (P)
      (curveBranchSymbol qY pY c hu (L) B.projection B.birational t.val
        (normalizedFibre_outside f c B x hx t)
        (normalizedCurveFunction c B.projection B.birational a))) =
      ∑ᶠ y : CurveImageFibre f c x, (P)
        (curveLocalSymbol qY pY c hu hc (L) y.val (curveImageFibre_outside f c x hx y)
          y.property.2 a) := by
  rw [finsum_normalizedFibre]
  apply finsum_congr
  intro y
  have := curveBranchesAbove_finite c B.projection y.val
  let := Fintype.ofFinite (CurveBranchesAbove c B.projection y.val)
  rw [← finsum_curveBranchSymbol qY pY c hu hc (L) B.projection B.birational y.val
    (curveImageFibre_outside f c x hx y) y.property.2 a, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  rfl

include hc hd hs in
/-- The local symbols at all the points of a normalization over a point
of the image curve sum to the local symbols of the field norm downstairs. -/
theorem finsum_curveBranchSymbol_push (a : Additive B.scheme.functionFieldˣ) :
    (∑ᶠ t : NormalizedFibre f c B x, (P)
      (curveBranchSymbol qY pY c hu (L) B.projection B.birational t.val
        (normalizedFibre_outside f c B x hx t) a)) =
    ∑ᶠ s : CurveBranchesAbove (d) A.projection x,
      curveBranchSymbol q p (d) hu I A.projection A.birational s.val
        (curveBranchAbove_outside (d) A.projection x hx s)
        (Additive.ofMul (denseFieldNorm (A.map B f rfl) (A.map_dense B f rfl) a.toMul)) := by
  obtain ⟨b, rfl⟩ := (normalizedCurveFunction c B.projection B.birational).surjective a
  have he := normalizedCurveFunction_norm f c A.projection B.projection
    A.birational B.birational (A.map B f rfl) (A.map_dense B f rfl)
    (NormalizedComponent.map_projection B f A) b
  rw [finsum_push_normalizedFibre q p f qY pY I c hu hc B x hx,
    finsum_modulusPush_curveLocalSymbol q p f qY pY I c hu hc hd x hx hs,
    ← finsum_curveBranchSymbol q p (d) hu hd I A.projection A.birational x hx hs]
  exact finsum_congr fun s => congrArg
    (curveBranchSymbol q p (d) hu I A.projection A.birational s.val
      (curveBranchAbove_outside (d) A.projection x hx s)) (Additive.toMul.injective he)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
