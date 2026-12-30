/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.Divisor
public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Artin
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DivisorArtin
public import Nyll.EtaleFundamentalGroups.Inertia.ProperCurveFrobenius
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTrdegEqOne
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve

/-! # Curve reciprocity via unramified class field theory -/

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

/-- At the geometric generic point, the Artin map on zero-cycles is exactly
the absolute Artin map on the unramified ray class of the associated divisor. -/
theorem artin_eq_unramified (a : ZeroCycle X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (artin c η a).toMul = unramifiedEquivAbelian c (rayClassAbsoluteArtin 0
      (ofDivisor (Multiplicative.ofAdd (divisorEquiv c a)))) := by
  intro base alg tower curve principal
  refine Finsupp.induction_linear a ?_ ?_ ?_
  · rw [map_zero, toMul_zero, map_zero, ofAdd_zero, map_one, map_one, map_one]
  · intro b d hb hd
    rw [map_add, toMul_add, map_add, ofAdd_add, map_mul, map_mul, map_mul, hb, hd]
  · intro x n
    have hn : Finsupp.single x n = n • ZeroCycle.point x := (Finsupp.smul_single_one x n).symm
    rw [hn, map_zsmul, toMul_zsmul, artin_point, toMul_ofMul, map_zsmul, ofAdd_zsmul,
      map_zpow, map_zpow, map_zpow, divisorEquiv_point, rayClassAbsoluteArtin_ofDivisor_single,
      unramifiedEquivAbelian_frobenius]

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

/-- Exactness on a smooth proper curve over the original finite base. The
curve need not be geometrically connected. -/
theorem artin_eq_zero_iff (a : ZeroCycle X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    artin c z a = 0 ↔ Divisor.IsPrincipal (divisorEquiv c a) := by
  intro base
  obtain ⟨hc, he⟩ := literalCurveModel_functionField_properties c
  obtain ⟨alg, ht, hF⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  let e := abelianBasePoint z η
  let r := rayClassAbsoluteArtin (0 : AlgebraicCurve.Modulus k F)
  let u := unramifiedEquivAbelian c
  have hr : Function.Injective r := rayClassAbsoluteArtin_injective _
  change (artin c z a).toMul = (1 : TopologicalAbelianization π₁ᵉᵗ(z)) ↔ _
  rw [← map_eq_one_iff e e.injective, artin_basePoint, artin_eq_unramified,
    map_eq_one_iff u u.injective, map_eq_one_iff r hr, ofDivisor_eq_one_iff]

end HigherDimensionalClassFieldTheory.Curves
