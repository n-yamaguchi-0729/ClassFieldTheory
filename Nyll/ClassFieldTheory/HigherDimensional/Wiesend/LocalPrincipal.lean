/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameCurveKernel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.PrincipalImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRayComparison

/-! # Principal units and wild inertia at a point of a partial compactification -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [Finite k] {C D : Scheme.{u}} [IsIntegral D]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] (j : C ⟶ D)
    [IsOpenImmersion j] [IsCurve k (j ≫ d)]

local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "p₀" => C.fromSpecStalk (genericPoint C)
local notation "hp₀" =>
  Eq.trans (Category.assoc p₀ j d) (fromSpecStalk_genericPoint_comp_base (j ≫ d))
local notation "η" => C.genericExtensionMorphism Ω
local notation "v" => closedPointPlace (j ≫ d)

/-- Principal units from just one point of a smooth partial compactification.
A point of the original curve contributes the trivial subgroup. -/
def localPrincipal (x : closedPoints D) : AddSubgroup (CurveClasses (j ≫ d)) :=
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  (Subgroup.toAddSubgroup (G := OpenCurveClasses v))
    (principalImage v (closedPointSourcePlace d (p₀ ≫ j) hp₀ x))

theorem localPrincipal_le_curveWild (x : closedPoints D) :
    localPrincipal d j x ≤ curveWild (j ≫ d) := by
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  have := essFiniteType_functionField (j ≫ d)
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  exact Subgroup.toAddSubgroup.monotone
    (principalImage_le v _ (reducedBoundary_spec (j ≫ d)).1
      (closedPointSourcePlace d (p₀ ≫ j) hp₀ x))

/-- All points of a proper smooth completion detect the wild subgroup
in every discrete quotient of the original curve group. -/
theorem curveWild_le_of_localPrincipal [IsProper d] (H : AddSubgroup (CurveClasses (j ≫ d)))
    (ho : IsOpen (H : Set (CurveClasses (j ≫ d)))) (h : ∀ x, localPrincipal d j x ≤ H) :
    curveWild (j ≫ d) ≤ H := by
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  let B : Subgroup (OpenCurveClasses v) := (Subgroup.toAddSubgroup (G := OpenCurveClasses v)).symm H
  refine boundaryUnits_le_of_principalImage v (reducedBoundary (j ≫ d))
    (fun w => ((reducedBoundary_spec (j ≫ d)).2 w).mp) B ho ?_
  intro w
  obtain ⟨x, rfl⟩ := (openSourcePlaceEquiv d j).surjective w
  nyll_kernel_exact h x

/-- Wild inertia in the absolute Galois group using all primes over the
specified point of the partial compactification. -/
def localWildImage (x : closedPoints D) : Subgroup Gal(Ω/F) :=
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  absoluteNormalizationWildImageAt k F Ω d j p₀ x.val (mem_closedPoints_iff.mp x.property)

/-- The abelian image of the wild loops at one point is precisely
the Artin image of the corresponding local principal units. -/
theorem localWildImage_iff (x : closedPoints D) (g : TopologicalAbelianization π₁ᵉᵗ(η)) :
    (∃ σ ∈ localWildImage d j x, TopologicalAbelianization.mk _
      (fieldSourceAbsoluteGaloisHom F Ω p₀ σ) = g) ↔
      ∃ a ∈ localPrincipal d j x, (curveArtin (j ≫ d) η a).toMul = g := by
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  have := essFiniteType_functionField (j ≫ d)
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  have he := principalImage_iff v (closedPointSourcePlace d (p₀ ≫ j) hp₀ x)
    (fun a => (curveArtin (j ≫ d) η a).toMul) (genericAbelianProjection η)
    (fun a => by nyll_kernel_exact curveArtin_ideleClass (j ≫ d) η a) g
  rw [← absoluteNormalizationWildImageAt_map_localUnits d j p₀ hp₀ x] at he
  refine Iff.trans ?_ he
  constructor
  · rintro ⟨σ, hs, rfl⟩
    exact ⟨_, ⟨σ, hs, rfl⟩, genericAbelianProjection_mk σ⟩
  · rintro ⟨_, ⟨σ, hs, rfl⟩, rfl⟩
    exact ⟨σ, hs, (genericAbelianProjection_mk σ).symm⟩

end HigherDimensionalClassFieldTheory.Wiesend
