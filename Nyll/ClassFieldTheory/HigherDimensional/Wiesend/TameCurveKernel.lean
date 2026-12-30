/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GenericArtin
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnits
public import Nyll.EtaleFundamentalGroups.Tame.RayClass
import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The Artin image of the principal units in a curve fundamental group -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (d : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : X ⟶ C) [IsOpenImmersion j]

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "η" => X.genericExtensionMorphism Ω
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(η)
local notation "τ" => TopologicalAbelianization.map (tameProjection d j η)
local notation "m" => openSourceBoundaryModulus d j

/-- The generic-field preimage of the tame abelian kernel is the
absolute Artin image of the reduced ray subgroup. -/
theorem generic_tame_kernel [IsNormalIntegral X] :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      [HasPrincipalDivisors k F] (g : localAbsoluteAbelianProfinite F),
      τ (genericAbelianProjection η g) = 1 ↔ g ∈ artinRaySubgroup m := by
  intro base alg tower ff pr g
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk _ g
  rw [← (tameRayEquiv d j).injective.eq_iff, map_one]
  erw [genericAbelianProjection_mk, TopologicalAbelianization.map_apply_mk]
  exact (iff_of_eq (congrArg (· = 1) (tameRayHom_fieldSource d j σ))).trans
    (QuotientGroup.eq_one_iff _)

variable [IsCurve k (j ≫ d)]

private theorem image_on_ray {K : Type u} [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    {I : Type u} {H : Type*} (v : I → Place k K) (D : FunctionField.RayClass.Modulus k K)
    (f : Additive (OpenCurveClasses v) → H) (q : localAbsoluteAbelianProfinite K → H)
    (T : H → Prop) (hs : Function.Surjective q)
    (he : ∀ a, f (Additive.ofMul (toOpenCurveClasses v a)) = q (FunctionField.absoluteArtin k K a))
    (ht : ∀ g, T (q g) ↔ g ∈ artinRaySubgroup D) (x : H) :
    T x ↔ ∃ b ∈ (Subgroup.toAddSubgroup (G := OpenCurveClasses v)) (boundaryUnits v D),
      f b = x := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := hs x
    obtain ⟨a, ha, e⟩ := (ht g).mp h
    exact ⟨Additive.ofMul (toOpenCurveClasses v a), ⟨a, ha, rfl⟩, (he a).trans (congrArg q e)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    change T (f (Additive.ofMul (toOpenCurveClasses v a)))
    rw [he]
    exact (ht _).mpr ⟨a, ha, rfl⟩

private theorem curveArtin_image {L : Type u} [Field L] [IsSepClosed L]
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (z : Spec (.of L) ⟶ X) (T : TopologicalAbelianization π₁ᵉᵗ(z) → Prop) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F],
      (∀ x, T (genericAbelianProjection z x) ↔ x ∈ artinRaySubgroup (reducedBoundary c)) →
      ∀ g, T g ↔ ∃ a ∈ curveWild c, (curveArtin c z a).toMul = g := by
  intro base cv alg tower ff ht g
  let v := closedPointPlace c
  refine image_on_ray v (reducedBoundary c)
    (fun a => (curveArtin c z a).toMul) (genericAbelianProjection z) T
    (genericAbelianProjection_ker c z).1 ?_ ?_ g
  · intro a
    nyll_kernel_exact curveArtin_ideleClass c z a
  · intro x
    nyll_kernel_exact ht x

/-- The full wild kernel on the abelianization is hit by the actual
principal units. No closure or change to a completed class group occurs. -/
theorem curveArtin_tame_kernel (g : Π) :
    τ g = 1 ↔ ∃ a ∈ curveWild (j ≫ d), (curveArtin (j ≫ d) η a).toMul = g := by
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  have : Smooth (j ≫ d) := SmoothOfRelativeDimension.smooth 1 _
  have := Smooth.isNormalIntegral_of_isIntegral (j ≫ d)
  have := essFiniteType_functionField (j ≫ d)
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  refine curveArtin_image (j ≫ d) η (fun x => τ x = 1) ?_ g
  intro x
  rw [reducedBoundary_eq d j]
  nyll_kernel_exact generic_tame_kernel d j x

/-- Elementwise form in terms of the original, nonabelian wild kernel. -/
theorem curveWild_image_iff (g : Π) :
    (∃ γ : π₁ᵉᵗ(η), tameProjection d j η γ = 1 ∧ TopologicalAbelianization.mk _ γ = g) ↔
      ∃ a ∈ curveWild (j ≫ d), (curveArtin (j ≫ d) η a).toMul = g := by
  rw [← curveArtin_tame_kernel]
  change _ ↔ g ∈ (τ).toMonoidHom.ker
  rw [TopologicalAbelianization.ker_map_of_surjective _ (tameProjection_surjective d j η)]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
