/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCurve
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.IntegralDecomposition
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorPoint
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointArtinFrobenius
public import Nyll.EtaleFundamentalGroups.Frobenius.Spectrum

/-! # Uniformizers and closed-point Frobenius without a conductor bound -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace ClassFormation LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
  {X : Scheme.{u}} [IsIntegral X] (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] (z : Spec (.of L) ⟶ X)

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "p" => X.fromSpecStalk (genericPoint X)
local notation "η" => X.genericExtensionMorphism Ω

/-- Lift Frobenius to the absolute abelian decomposition group first. Its
degree there singles out a local element of order one, even without any
restriction on the ramification allowed at the points at infinity. -/
theorem exists_uniformizer_genericAbelianProjection (x : closedPoints X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let v := closedPointPlace c x
    let := c.finite_residueField_of_closed x
    ∃ a : v.adicCompletionˣ, (FunctionField.IdeleGroup.localOrder v a).toAdd = 1 ∧
      genericAbelianProjection z (FunctionField.placeAbsoluteArtin v a) =
        closedPointFrobenius z x := by
  intro base alg tower ff principal v finX
  have : Finite v.ResidueField := FunctionField.finite_residueField k F v
  let := Fintype.ofFinite v.ResidueField
  let κ := SeparableClosure v.ResidueField
  obtain ⟨Q, hmax⟩ := Ideal.exists_maximal (integralClosure v.toValuationSubring Ω)
  have : Q.IsMaximal := hmax
  have : Q.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under v.toValuationSubring Q)).symm⟩
  obtain ⟨t, d, hd, hray⟩ :=
    exists_closedPoint_frobenius_decomposition_ray c x 0 rfl κ Q
  let g := localAbsoluteAbelianizationQuotientMap F d.val
  have hg : g ∈ (FunctionField.placeAbsoluteArtin v).range.topologicalClosure := by
    rw [FunctionField.placeAbsoluteArtin_closure_eq_decomposition v Q]
    exact ⟨d, rfl⟩
  have hdeg : FunctionField.absoluteAbelianDegree k F g =
      Multiplicative.ofAdd ((1 * (v.extendConstants (algebraicClosure k F)).deg : ℤ) : ZHat) := by
    unfold g
    rw [← rayAbelianDegree_mk (0 : FunctionField.RayClass.Modulus k F), hray,
      rayAbelianDegree_arithmeticRayFrobenius, one_mul, Int.cast_natCast]
  obtain ⟨a, ha, he⟩ := exists_local_of_degree_in_closure v g hg 1 hdeg
  refine ⟨a, ha, ?_⟩
  rw [he]
  change abelianBasePoint η z (TopologicalAbelianization.mk π₁ᵉᵗ(η)
    (fieldSourceAbsoluteGaloisHom F Ω p d.val)) = _
  rw [← hd, ← fieldPointFrobenius_eq _ _ κ t,
    abelianBasePoint_fieldPointFrobenius, closedPointPlaceResiduePoint_eq_fromSpecResidueField]
  let e := IsLocalRing.ResidueField.mapEquiv (closedPointStalkValuationEquiv c x)
  exact closedPointFrobenius_of_card z x (k := v.ResidueField) _ (Nat.card_congr e.toEquiv)

/-- The reciprocal image of the intrinsic point class is exactly its
arithmetic Frobenius. This applies to every descent of absolute Artin. -/
theorem openCurveReciprocity_point (x : closedPoints X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let v := closedPointPlace c
    let := c.finite_residueField_of_closed x
    ∀ ρ : OpenCurveClasses v →ₜ* TopologicalAbelianization π₁ᵉᵗ(z),
      (∀ a, ρ (toOpenCurveClasses v a) =
        genericAbelianProjection z (FunctionField.absoluteArtin k F a)) →
      ρ (openCurvePoint v x) = closedPointFrobenius z x := by
  intro base alg tower ff principal v finX ρ hρ
  exact openCurvePoint_map v (genericAbelianProjection z) ρ hρ x _
    (exists_uniformizer_genericAbelianProjection c z x)

end HigherDimensionalClassFieldTheory
