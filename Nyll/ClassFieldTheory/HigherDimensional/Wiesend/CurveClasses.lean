/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCurveFrobenius
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.Divisor
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The curve summands in the geometric Wiesend group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace ProCGroups.Abelian EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
  {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

omit [Finite k] in
/-- The curve structure on the function field used by all the summands. -/
theorem curveFunctionField :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    IsCurveOver k F := by
  intro base
  exact isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
    c (RingEquiv.refl F) (fun _ ↦ rfl)

/-- The full, possibly wildly ramified group, written additively to form
a direct sum. There is no choice of finite map to a rational curve here. -/
def CurveClasses : Type u :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  Additive (OpenCurveClasses v)

instance : AddCommGroup (CurveClasses c) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  let _ := FunctionField.IdeleClassGroup.commGroup k F
  let _ : CommGroup (OpenCurveClasses v) := QuotientGroup.Quotient.commGroup _
  change AddCommGroup (Additive (OpenCurveClasses v))
  infer_instance

instance : TopologicalSpace (CurveClasses c) := by
  unfold CurveClasses
  infer_instance

instance : IsTopologicalAddGroup (CurveClasses c) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  nyll_kernel_exact (inferInstance : IsTopologicalAddGroup (Additive (OpenCurveClasses v)))

/-- A branch of a closed point in the curve summand. -/
def curvePoint (x : closedPoints X) : CurveClasses c :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  Additive.ofMul (openCurvePoint v x)

/-- The original, unnormalized degree, used to glue the summands. -/
def curveDegree : CurveClasses c →+ ℤ :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  (openCurveBaseDegree v).toMonoidHom.toAdditiveLeft

omit [Finite k] in
theorem continuous_curveDegree : Continuous (curveDegree c) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact continuous_toAdd.comp ((openCurveBaseDegree v).continuous.comp continuous_toMul)

theorem curveDegree_point (x : closedPoints X) :
    curveDegree c (curvePoint c x) = (c.residueDegree x.val : ℤ) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact (openCurveBaseDegree_point v x).trans (congrArg Nat.cast (Curves.closedPointPlace_deg c x))

theorem locallyCompact_curveClasses : LocallyCompactSpace (CurveClasses c) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  have : LocallyCompactSpace (FunctionField.IdeleClassGroup k F) :=
    FunctionField.IdeleClassGroup.locallyCompactSpace
  change LocallyCompactSpace (OpenCurveClasses v)
  infer_instance

variable (z : Spec (.of L) ⟶ X)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

/-- The reciprocity map needed for gluing exists intrinsically on each
normalization, with the full closed-point and topology specifications. -/
theorem exists_curveArtin :
    ∃ ρ : CurveClasses c →+ B, Continuous ρ ∧ Function.Injective ρ ∧ DenseRange ρ ∧
      ∀ x : closedPoints X, let := c.finite_residueField_of_closed x;
        ρ (curvePoint c x) = Additive.ofMul (closedPointFrobenius z x) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  obtain ⟨ρ, D, hρ, _, hi, hd, _⟩ := openCurveReciprocity_exact c z
  refine ⟨ρ.toMonoidHom.toAdditive, ρ.continuous, hi, hd, ?_⟩
  intro x finX
  nyll_kernel_exact congrArg Additive.ofMul (openCurveReciprocity_point c z x ρ hρ)

/-- The full group is totally disconnected even with wild ramification. -/
theorem totallyDisconnected_curveClasses : TotallyDisconnectedSpace (CurveClasses c) := by
  let η := X.genericExtensionMorphism (SeparableClosure F)
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(η)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(η)) (Subgroup.isClosed_closedCommutator _)
  obtain ⟨ρ, hc, hi, _⟩ := exists_curveArtin c η
  exact ⟨isTotallyDisconnected_of_image hc.continuousOn hi
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end HigherDimensionalClassFieldTheory.Wiesend
