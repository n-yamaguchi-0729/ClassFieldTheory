/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GenericArtin
import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Ordinary boundary units as the kernel of passage to a proper curve -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [Finite k] {X C : Scheme.{u}}

section Supplied

variable {K : Type u} [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K] [HasPrincipalDivisors k K]
    [IsIntegral C] (d : C ⟶ Spec (.of k)) [IsProper d] [SmoothOfRelativeDimension 1 d]
    (p : Spec (.of K) ⟶ C) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ d = Spec.map (CommRingCat.ofHom (algebraMap k K)))

include hp in
/-- In any presentation of the generic field, passing to a smooth
proper curve kills exactly the image of the product of local units. -/
theorem proper_generic_artin_eq_one_iff (a : FunctionField.IdeleClassGroup k K) :
    TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom K (SeparableClosure K) p)
      (FunctionField.absoluteArtin k K a) = 1 ↔
      a ∈ rayClassSubgroup (0 : FunctionField.RayClass.Modulus k K) := by
  let _ : Algebra k C.functionField := (baseToFunctionField d).toAlgebra
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have := Smooth.isNormalIntegral_of_isIntegral d
  let u := fieldSourceAbsoluteGaloisHom K (SeparableClosure K) p
  have hs := fieldSourceAbsoluteGaloisHom_surjective K (SeparableClosure K) p
  let e := closedPointSourcePlaceEquiv d p hp
  have he : (TopologicalAbelianization.map u).toMonoidHom.ker =
      artinRaySubgroup (0 : FunctionField.RayClass.Modulus k K) := by
    rw [TopologicalAbelianization.ker_map_of_surjective u hs,
      artinRaySubgroup_eq_topologicalClosure_iSup]
    refine (fieldSourceAbsoluteGaloisHom_ker_localUnits d p hp).trans ?_
    exact congrArg Subgroup.topologicalClosure (e.surjective.iSup_comp
      (fun w : Place k K => placeArtinUnitImage w 0))
  change FunctionField.absoluteArtin k K a ∈ (TopologicalAbelianization.map u).toMonoidHom.ker ↔ _
  rw [he]
  exact Subgroup.mem_map_iff_mem (f := (FunctionField.absoluteArtin k K).toMonoidHom)
    FunctionField.absoluteArtin_injective

end Supplied

variable (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : C ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : X ⟶ C) [IsOpenImmersion j] (hj : j ≫ d = c)

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "p" => X.fromSpecStalk (genericPoint X)
local notation "η" => (ξ F Ω ≫ p)

omit [IsProper d] in
private theorem completion_iff_generic (a : CurveClasses c) :
    curvePush c d j hj a = 0 ↔
      abelianFundamentalGroupHom η j (ξ F Ω ≫ p ≫ j) (curveArtin c η a).toMul = 1 := by
  let y := ξ F Ω ≫ p ≫ j
  rw [curveArtin_push c η d j hj (ξ F Ω ≫ p ≫ j) a, ← (injective_curveArtin d y).eq_iff,
    map_zero]
  rfl

omit [IsProper d] in
private theorem completion_iff_artin (a : CurveClasses c) (g : localAbsoluteAbelianProfinite F)
    (he : (curveArtin c η a).toMul = genericAbelianProjection η g) :
    curvePush c d j hj a = 0 ↔
      TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω (p ≫ j)) g = 1 := by
  rw [completion_iff_generic c d j hj a, he, genericAbelianProjection_map]

private theorem completion_iff_ray :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      [HasPrincipalDivisors k F] (b : FunctionField.IdeleClassGroup k F),
      curvePush c d j hj (Additive.ofMul (toOpenCurveClasses (closedPointPlace c) b)) = 0 ↔
        b ∈ rayClassSubgroup (0 : FunctionField.RayClass.Modulus k F) := by
  intro base alg tower ff pr b
  have hp : (p ≫ j) ≫ d = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    rw [Category.assoc, hj]
    exact fromSpecStalk_genericPoint_comp_base c
  apply Iff.trans _ (proper_generic_artin_eq_one_iff d (p ≫ j) hp b)
  apply completion_iff_artin c d j hj
  nyll_kernel_exact curveArtin_ideleClass c η b

theorem curvePush_completion_ker : (curvePush c d j hj).ker = curveUnits c := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  let v := closedPointPlace c
  have he (b : FunctionField.IdeleClassGroup k F) := completion_iff_ray c d j hj b
  have hs : Function.Surjective (fun b : FunctionField.IdeleClassGroup k F =>
      (Additive.ofMul (toOpenCurveClasses v b) : CurveClasses c)) :=
    QuotientGroup.mk'_surjective (interiorUnitClasses v)
  apply le_antisymm
  · intro x hx
    obtain ⟨b, rfl⟩ := hs x
    exact ⟨b, (he b).mp hx, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact (he b).mpr hb

end HigherDimensionalClassFieldTheory.Wiesend
