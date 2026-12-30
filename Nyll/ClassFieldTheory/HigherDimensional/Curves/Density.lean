/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Basic
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ArtinComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DivisorDensity
public meta import Nyll.SchemeTheory.Compat.KernelExact

/-! # Density of closed-point Frobenius classes on a smooth proper curve -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "η" => X.genericExtensionMorphism Ω

private theorem dense_transport {A B C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
    (d : A → B) (h : Function.Surjective d) (e : C → D) (hs : Function.Surjective e)
    (hc : Continuous e) (g : A → D) {f : B → C} (hf : DenseRange f)
    (he : ∀ a, g a = e (f (d a))) : DenseRange g := by
  refine Dense.mono ?_ (hs.denseRange.comp hf hc)
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := h b
  exact ⟨a, he a⟩

private theorem generic_artin_dense :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    DenseRange (fun a : ZeroCycle X ↦ (artin c η a).toMul) := by
  intro base alg tower curve principal
  let e := @unramifiedEquivAbelian k _ _ X _ c _ _ alg tower curve principal
  have hr := @denseRange_divisorArtin k F _ _ base principal _ alg tower curve
  have he := fun a ↦ @artin_eq_unramified k _ _ X c _ _ _ a alg tower curve principal
  refine dense_transport (divisorEquiv c) (divisorEquiv c).surjective e e.surjective
    e.continuous (fun a ↦ (artin c η a).toMul) hr ?_
  nyll_kernel_exact he

/-- Unramified ray classes give a dense set of Frobenius products. -/
theorem artin_denseRange : DenseRange (artin c η).toMultiplicativeLeft := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  obtain ⟨hc, he⟩ := literalCurveModel_functionField_properties c
  obtain ⟨alg, ht, hF⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  exact DenseRange.of_comp (g := Multiplicative.ofAdd) (generic_artin_dense c)

/-- Reciprocity has dense image at every geometric base point. -/
theorem reciprocity_denseRange {L : Type u} [Field L] [IsSepClosed L]
    (z : Spec (.of L) ⟶ X) : DenseRange (reciprocity c z).toMultiplicativeLeft := by
  let e := abelianBasePoint η z
  have hd := e.surjective.denseRange.comp (artin_denseRange c) e.continuous
  refine Dense.mono ?_ hd
  rintro _ ⟨a, rfl⟩
  refine ⟨Multiplicative.ofAdd (ChowZero.classOf c a.toAdd), ?_⟩
  change (reciprocity c z (ChowZero.classOf c a.toAdd)).toMul = _
  rw [reciprocity_classOf]
  exact (artin_basePoint c η z a.toAdd).symm

end HigherDimensionalClassFieldTheory.Curves
