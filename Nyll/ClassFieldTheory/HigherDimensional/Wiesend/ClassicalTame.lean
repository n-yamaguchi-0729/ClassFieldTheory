/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity
public import Nyll.ProCGroups.Abelian.QuotientPresentation

/-! # Reduced ray classes and tame Wiesend classes on a smooth curve -/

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

theorem rayClassSubgroup_map :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    (rayClassSubgroup (reducedBoundary c)).map (fromIdeleClass c).toMonoidHom =
      (wildSubgroup c).toSubgroup := by
  intro base cv
  ext b
  rw [wildSubgroup_curve]
  change (∃ a : I, a ∈ rayClassSubgroup (reducedBoundary c) ∧ fromIdeleClass c a = b) ↔
    (curveEquiv c b.toAdd).toMul ∈ boundaryUnits v (reducedBoundary c)
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [fromIdeleClass_apply, ContinuousAddEquiv.apply_symm_apply]
    rfl
  · rintro ⟨a, ha, he⟩
    refine ⟨a, ha, Multiplicative.toAdd.injective ?_⟩
    rw [fromIdeleClass_apply, ContinuousAddEquiv.symm_apply_eq]
    exact congrArg Multiplicative.toAdd he

/-- Passing to tame Wiesend classes amounts to imposing the reduced
ray modulus, with no choice of compactification. -/
def tameRayClassEquiv :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    let _ := FunctionField.IdeleClassGroup.commGroup k L
    RayClassGroup (reducedBoundary c) ≃* Multiplicative (TameClasses c) := by
  intro base cv comm
  have h := interiorUnitClasses_le_rayClassSubgroup v (reducedBoundary c)
    fun i ↦ ((reducedBoundary_spec c).2 _).mpr ⟨i, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq (sup_eq_left.mpr h).symm).trans
    (quotientPresentation _ _ _ _ (surjective_fromIdeleClass c) (fromIdeleClass_ker c)
      (rayClassSubgroup_map c))

@[simp]
theorem tameRayClassEquiv_mk :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    let _ := FunctionField.IdeleClassGroup.commGroup k L
    ∀ a : I, (tameRayClassEquiv c (QuotientGroup.mk a)).toAdd =
      tameQuotient c (fromIdeleClass c a).toAdd := by
  intro base cv comm a
  rfl

theorem tameRayClassEquiv_symm_mk :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    let _ := FunctionField.IdeleClassGroup.commGroup k L
    ∀ a : I, (tameRayClassEquiv c).symm
      (Multiplicative.ofAdd (tameQuotient c (fromIdeleClass c a).toAdd)) = QuotientGroup.mk a := by
  intro base cv comm a
  exact (tameRayClassEquiv c).symm_apply_apply (QuotientGroup.mk a)

theorem tameDegree_rayClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    let _ := FunctionField.IdeleClassGroup.commGroup k L
    ∀ a : I, tameDegree c (tameRayClassEquiv c (QuotientGroup.mk a)).toAdd =
      (FunctionField.IdeleClassGroup.degree a).toAdd := by
  intro base cv comm a
  rw [tameRayClassEquiv_mk, tameDegree_mk, degree_fromIdeleClass]

theorem tameReciprocity_rayClass {E : Type u} [Field E] [IsSepClosed E]
    (z : Spec (.of E) ⟶ X) :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    let _ := FunctionField.IdeleClassGroup.commGroup k L
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L] (a : I),
      (tameReciprocity c z (tameRayClassEquiv c (QuotientGroup.mk a)).toAdd).toMul =
        toTame c z (genericAbelianProjection z (FunctionField.absoluteArtin k L a)) := by
  intro base cv comm alg tower ff a
  rw [tameRayClassEquiv_mk, tameReciprocity_mk, reciprocity_fromIdeleClass]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
