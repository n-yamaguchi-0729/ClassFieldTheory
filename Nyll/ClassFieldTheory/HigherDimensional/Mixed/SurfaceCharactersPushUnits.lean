/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPushNorm

/-! # Local vanishing for the norm from a singular curve

There is no normality condition on the image curve. All the points in
the fibre are tested on the original curve, then the norm is taken on
finite normalizations. -/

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

section Normalization

variable {S T : Scheme.{u}} [IsIntegral T] [IsIntegral S] [IsNormal T] [IsNormal S]
    (i : T ⟶ (integralComponentAt (f c.val)).subscheme)
    (j : S ⟶ (integralComponentAt c.val).subscheme)
    [IsFinite i] [IsFinite j] (hi : IsBirational i) (hj : IsBirational j)
    (g : S ⟶ T) [IsFinite g] (hg : DenseRange g) (he : g ≫ i = j ≫ curveImageMap f c)

include he hg hi hj in
omit [JacobsonSpace Y] in
theorem curveLocalSymbol_norm_eq_zero_of_normalization (a : K (Y.residueField c.val) 1)
    (ha : ∀ t : closedPoints S, f ((j ≫ (κ)) t.val) = x.val →
      (normalizedCurveFunction c j hj a).toMul ∈
        DVR.principal S.functionField (((A).val.comap (j ≫ (κ))).stalkIdeal t.val)) :
    curveLocalSymbol q p (d) hu hd I x hx hs (curveFunctionNorm f c a) = 0 := by
  have := LocallyOfFiniteType.isNoetherian ((ι) : (Z).subscheme ⟶ X)
  have := LocallyOfFiniteType.isNoetherian (κ)
  have := LocallyOfFiniteType.isNoetherian i
  have := LocallyOfFiniteType.isNoetherian j
  have hT := height_genericPoint_finite_birational
    ((height_genericPoint_integralComponent (f c.val)).trans (d).property) i hi
  have hS := height_genericPoint_finite_birational
    ((height_genericPoint_integralComponent c.val).trans c.property) j hj
  have he' : g ≫ i ≫ (ι) = (j ≫ (κ)) ≫ f := by
    rw [← Category.assoc, he, Category.assoc, curveImageMap_subschemeι, Category.assoc]
  apply curveLocalSymbol_eq_zero_of_normalization q p (d) hu hd I i hi
  intro z hz
  rw [normalizedCurveFunction_norm f c i j hi hj g hg he]
  apply denseFieldNorm_mem_principal hT hS g hg
  intro y hy
  rw [← Scheme.IdealSheafData.comap_comp, he', Scheme.IdealSheafData.comap_comp]
  apply ha ⟨y, branch_closed hT hS g hg z y hy⟩
  change ((j ≫ (κ)) ≫ f) y = x.val
  rw [← he', Scheme.Hom.comp_apply, hy]
  exact hz

include hi hj in
theorem curveLocalSymbol_norm_eq_zero_of_branch (a : K (Y.residueField c.val) 1)
    (ha : ∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val = x.val →
      a ∈ curveBranchUnits c hc (A) y) :
    curveLocalSymbol q p (d) hu hd I x hx hs (curveFunctionNorm f c a) = 0 := by
  have := hj.isDominant
  have hk : DenseRange (j ≫ curveImageMap f c) :=
    (inferInstance : IsDominant (j ≫ curveImageMap f c)).denseRange
  let k := j ≫ curveImageMap f c
  apply curveLocalSymbol_norm_eq_zero_of_normalization q p f I c hu hd x hx hs i j hi hj
    (liftFiniteBirational i hi k hk) (liftFiniteBirational_dense i hi k hk)
    (liftFiniteBirational_comp i hi k hk)
  intro t ht
  have ht' : (j ≫ (κ)) t.val ∉ f ⁻¹ᵁ U := fun h => hx (ht ▸ (show f ((j ≫ (κ)) t.val) ∈ U from h))
  let v : CurveBranches c j (f ⁻¹ᵁ U) := ⟨t, ht'⟩
  exact (curveBranchDiagonal_eq_zero_iff c (A) j _ v).mp
    (curveBranchDiagonal_eq_zero_of_unit c hc (A) j hj v a (ha (curveBranchCentre c j v) ht))

end Normalization

include qY in
theorem curveLocalSymbol_norm_eq_zero (a : K (Y.residueField c.val) 1)
    (ha : ∀ y : CurveBoundary (f ⁻¹ᵁ U) c, f y.val.val = x.val →
      a ∈ curveBranchUnits c hc (A) y) :
    curveLocalSymbol q p (d) hu hd I x hx hs (curveFunctionNorm f c a) = 0 := by
  let C : ClosedCurve q := ⟨(Z), inferInstance, pointOne_dimension (d), inferInstance⟩
  let D : ClosedCurve qY := ⟨(W), inferInstance, pointOne_dimension c, inferInstance⟩
  have : IsFinite (show C.normalized ⟶ (Z).subscheme from C.normalize) :=
    inferInstanceAs (IsFinite C.normalize)
  have : IsFinite (show D.normalized ⟶ (W).subscheme from D.normalize) :=
    inferInstanceAs (IsFinite D.normalize)
  exact curveLocalSymbol_norm_eq_zero_of_branch q p f I c hu hc hd x hx hs C.normalize
    D.normalize C.isBirational_normalize D.isBirational_normalize a ha

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
