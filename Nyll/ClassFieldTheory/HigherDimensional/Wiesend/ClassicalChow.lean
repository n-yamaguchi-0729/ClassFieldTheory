/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ChowComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalNormQuotient

/-! # Comparison of the global Artin, Wiesend and Kato–Saito presentations on a proper curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "L" => X.functionField
local notation "K" => Y.functionField
local notation "ηX" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "ηY" => Y.genericExtensionMorphism (SeparableClosure Y.functionField)

local notation "v" => closedPointPlace c
local notation "I" => FunctionField.IdeleClassGroup k L

variable [IsProper c]

/-- The two ways of passing from a Wiesend class on a proper curve to a
zero-cycle class agree, including on noncanonical idèle representatives. -/
theorem properCurveEquiv_curveEquiv (a : Classes c) :
    properCurveEquiv c (curveEquiv c a) = properEquiv c a := by
  obtain ⟨b, rfl⟩ := cycles_surjective c a
  rw [curveEquiv_cycles, properCurveEquiv_cycles, properEquiv_cycles]

/-- The full degree is retained on both sides of this comparison. -/
def ideleChowEquiv :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    OpenCurveClasses v ≃* Multiplicative (ChowZero c) := by
  intro base cv
  exact (ideleEquiv c).toMulEquiv.trans (properEquiv c).toMultiplicative

theorem ideleChowEquiv_apply :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ a : I, (ideleChowEquiv c (toOpenCurveClasses v a)).toAdd =
      properEquiv c (fromIdeleClass c a).toAdd := by
  intro base cv a
  rfl

theorem ideleChowEquiv_symm_classOf :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ b : ZeroCycle X, (ideleChowEquiv c).symm (Multiplicative.ofAdd (ChowZero.classOf c b)) =
      (curveCycles c b).toMul := by
  intro base cv b
  rw [← properEquiv_cycles, ← curveEquiv_cycles]
  change (curveEquiv c ((properEquiv c).symm (properEquiv c (cycles c b)))).toMul = _
  rw [AddEquiv.symm_apply_apply]

theorem degree_ideleChowEquiv :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ a : I, ChowZero.degree c (ideleChowEquiv c (toOpenCurveClasses v a)).toAdd =
      (FunctionField.IdeleClassGroup.degree a).toAdd := by
  intro base cv a
  rw [ideleChowEquiv_apply, properEquiv_degree, degree_fromIdeleClass]

/-- Kato–Saito reciprocity on the image of a global idèle class. -/
theorem reciprocity_ideleChowEquiv {E : Type u} [Field E] [IsSepClosed E] (z : Spec (.of E) ⟶ X) :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L] (a : I),
      (HigherDimensionalClassFieldTheory.reciprocity c z
        (ideleChowEquiv c (toOpenCurveClasses v a)).toAdd).toMul =
          genericAbelianProjection z (FunctionField.absoluteArtin k L a) := by
  intro base cv alg tower ff a
  rw [ideleChowEquiv_apply, properEquiv_reciprocity, reciprocity_fromIdeleClass]

variable (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsDominant f] (h : f ≫ d = c)

theorem chowPush_ideleChowEquiv [IsProper d] [IsFinite f] :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    ∀ a : I, ChowZero.push c d f h (ideleChowEquiv c (toOpenCurveClasses v a)).toAdd =
      (ideleChowEquiv d (toOpenCurveClasses (closedPointPlace d)
        (curveFieldNorm c d f h a))).toAdd := by
  intro src tgt cv dv a
  rw [ideleChowEquiv_apply, ideleChowEquiv_apply, ← properEquiv_push, push_fromIdeleClass]

end HigherDimensionalClassFieldTheory.Wiesend
