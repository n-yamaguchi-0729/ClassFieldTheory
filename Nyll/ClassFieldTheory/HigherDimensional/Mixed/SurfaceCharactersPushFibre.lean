/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPushUnits

/-! # Local symbols on the fibre of a curve over a boundary point -/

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

section Points

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y]

/-- Closed points over a fixed point of the base, restricted to one curve. -/
abbrev CurveImageFibre := {y : closedPoints Y // f y.val = x.val ∧ c.val ⤳ y.val}

theorem curveImageFibre_finite : Finite (CurveImageFibre f c x) := by
  have := (f.finite_preimage_singleton x.val).to_subtype
  exact Finite.of_injective
    (fun y : CurveImageFibre f c x => (⟨y.val.val, y.property.1⟩ : f ⁻¹' {x.val}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : f ⁻¹' {x.val} => t.val) h)))

include hx in
omit [IsFinite f] in
theorem curveImageFibre_outside (y : CurveImageFibre f c x) : y.val.val ∉ f ⁻¹ᵁ U :=
  show f y.val.val ∉ U from y.property.1.symm ▸ hx

/-- Regard a point above a closed boundary point as an omitted point of the curve. -/
def curveImageFibrePoint (y : CurveImageFibre f c x) : CurveBoundary (f ⁻¹ᵁ U) c :=
  ⟨y.val, curveImageFibre_outside f c x hx y, y.property.2⟩

include qY hu in
omit [IsFinite f] in
theorem exists_curveFunction_on_fibre (a : K (Y.residueField c.val) 1) :
    ∃ b : K (Y.residueField c.val) 1,
      (∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val = x.val → b - a ∈ curveBranchUnits c hc (A) y) ∧
      (∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val ≠ x.val → b ∈ curveBranchUnits c hc (A) y) := by
  classical
  obtain ⟨b, hb⟩ := exists_branch_approximation_outside qY c
    (show c.val ∈ f ⁻¹ᵁ U from hu) hc (A)
    (fun y => if f y.val = x.val then a else 0)
  refine ⟨b, fun y hy => ?_, fun y hy => ?_⟩
  · have h := hb y.val y.property.1 y.property.2
    rw [ite_eq_left hy] at h
    exact h
  · have h := hb y.val y.property.1 y.property.2
    rw [ite_eq_right hy, sub_zero] at h
    exact h

end Points

variable (a b : K (Y.residueField c.val) 1)
    (h₁ : ∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val = x.val →
      b - a ∈ curveBranchUnits c hc (pullModulus f I) y)
    (h₂ : ∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val ≠ x.val →
      b ∈ curveBranchUnits c hc (pullModulus f I) y)

include h₁ h₂ in
omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X] [IsFinite f] in
theorem finsum_curveLocalSymbol_fibre :
    (∑ᶠ y : CurveImageFibre f c x, (L (curveImageFibrePoint f c x hx y)) a) =
      -curvePrincipalClass qY pY c (A) b := by
  let g := curveImageFibrePoint f c x hx
  have hg : Function.Injective g := fun y z e =>
    Subtype.ext (congrArg (fun t : CurveBoundary (f ⁻¹ᵁ U) c => t.val) e)
  let l := fun y : CurveBoundary (f ⁻¹ᵁ U) c => (L y) b
  have hl : Function.support l ⊆ Set.range g := by
    intro y hy
    have h : f y.val.val = x.val := by
      by_contra he
      exact hy (curveLocalSymbol_eq_zero qY pY c hu hc (A) y.val
        y.property.1 y.property.2 b (h₂ y he))
    exact ⟨⟨y.val, h, y.property.2⟩, rfl⟩
  calc
    _ = ∑ᶠ y, l (g y) := by
      refine finsum_congr fun y => ?_
      symm
      apply sub_eq_zero.mp
      unfold l
      rw [← map_sub]
      exact curveLocalSymbol_eq_zero qY pY c hu hc (A) (g y).val (g y).property.1
        (g y).property.2 (b - a) (h₁ (g y) y.property.1)
    _ = ∑ᶠ y ∈ Set.range g, l y := (finsum_mem_range hg).symm
    _ = ∑ᶠ y, l y := by
      rw [← finsum_mem_univ l]
      exact finsum_mem_inter_support_eq' l _ _ fun y hy =>
        iff_of_true (hl hy) (Set.mem_univ _)
    _ = _ := finsum_curveLocalSymbol qY pY c hu hc (A) b

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
