/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.OpenCurveClasses
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public meta import Nyll.SchemeTheory.Compat.KernelExact
import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Unrestricted reciprocity for smooth open curves

We kill ordinary local units at the original closed points and keep
the complete multiplicative groups at all other places. No choice of
compactification or bound on wild ramification is required.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace ClassFormation LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
  {X : Scheme.{u}} [IsIntegral X] (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] (z : Spec (.of L) ⟶ X)

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "p" => X.fromSpecStalk (genericPoint X)
local notation "η" => X.genericExtensionMorphism Ω
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "v" => closedPointPlace c

/-- Generic restriction followed by change to the prescribed geometric
base point, on the full topological abelianizations. -/
def genericAbelianProjection : localAbsoluteAbelianProfinite F →ₜ* Π :=
  (ContinuousMonoidHom.ofClass (abelianBasePoint η z)).comp
    (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω p))

/-- The generic comparison on the nose, with the inertia kernel computed
in the function field of the given scheme. -/
theorem genericAbelianProjection_ker :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Surjective (genericAbelianProjection z) ∧
      (genericAbelianProjection z).toMonoidHom.ker =
        (⨆ x : closedPoints X, placeArtinUnitImage (v x) 0).topologicalClosure := by
  intro base alg tower ff principal
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := Smooth.isNormalIntegral_of_isIntegral c
  let f := fieldSourceAbsoluteGaloisHom F Ω p
  have hs := fieldSourceAbsoluteGaloisHom_surjective F Ω p
  refine ⟨(abelianBasePoint η z).surjective.comp
    (TopologicalAbelianization.surjective_map_of_surjective f hs), ?_⟩
  exact (MonoidHom.ker_comp_of_injective (TopologicalAbelianization.map f).toMonoidHom
    (abelianBasePoint η z).toMonoidHom (abelianBasePoint η z).injective).trans
      ((TopologicalAbelianization.ker_map_of_surjective f hs).trans
        (canonicalFieldSourceAbsoluteGaloisHom_ker_localUnits c))

/-- The full reciprocity map of the open curve is induced by the
absolute Artin map. The last arrow uses the arithmetic degree of the
original generic Galois group, over its full field of constants. -/
theorem openCurveReciprocity_exact :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∃ (ρ : OpenCurveClasses v →ₜ* Π) (D : Π →ₜ* Multiplicative ZHat),
      (∀ a, ρ (toOpenCurveClasses v a) =
        genericAbelianProjection z (FunctionField.absoluteArtin k F a)) ∧
      (∀ g, D (genericAbelianProjection z g) = FunctionField.absoluteAbelianDegree k F g) ∧
      Function.Injective ρ ∧ DenseRange ρ ∧ Function.MulExact ρ (degreeDefect D) ∧
      Function.Surjective (degreeDefect D) ∧
      ∃ e : (openCurveDegree v).ker ≃ₜ* D.toMonoidHom.ker, ∀ a, (e a).val = ρ a.val := by
  intro base alg tower ff principal
  have : TotallyDisconnectedSpace Π :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  obtain ⟨hs, he⟩ := genericAbelianProjection_ker c z
  nyll_kernel_exact openCurveClasses_sequence (B := Π) v (genericAbelianProjection z) hs he

/-- Kerz–Schmidt 8.2 on a smooth integral curve over a finite field.
The geometric isomorphism is topological, including in the presence of
wild inertia. No rational parameter or rational point is assumed. -/
theorem open_curve_sequence :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    let _ : IsCurveOver k F :=
      isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
        c (RingEquiv.refl F) (fun _ ↦ rfl)
    ∃ (ρ : OpenCurveClasses v →ₜ* Π) (D : Π →ₜ* Multiplicative ZHat),
      Function.Injective ρ ∧ DenseRange ρ ∧ Function.MulExact ρ (degreeDefect D) ∧
      Function.Surjective (degreeDefect D) ∧ Function.Surjective D ∧
      (∀ a, (D (ρ a)).toAdd = ((openCurveDegree v a).toAdd : ZHat)) ∧
      ∃ e : (openCurveDegree v).ker ≃ₜ* D.toMonoidHom.ker, ∀ a, (e a).val = ρ a.val := by
  intro base curve
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 _
  have := essFiniteType_functionField c
  obtain ⟨alg, tower, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  obtain ⟨ρ, D, hρ, hD, hi, hd, he, hs, hφ⟩ := openCurveReciprocity_exact c z
  refine ⟨ρ, D, hi, hd, he, hs, ?_, ?_, hφ⟩
  · intro n
    obtain ⟨g, hg⟩ := FunctionField.absoluteAbelianDegree_surjective k F n
    exact ⟨_, (hD g).trans hg⟩
  · intro a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (interiorUnitClasses v) a
    change (D (ρ (toOpenCurveClasses v b))).toAdd = _
    rw [hρ, hD, FunctionField.absoluteAbelianDegree_artin]
    rfl

end HigherDimensionalClassFieldTheory
