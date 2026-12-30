/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.OpenCurveClasses
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition

/-! # Closed-point classes and degree over the original base field -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K)

/-- Keep the original constant field for pushforward to higher dimension. -/
def openCurveBaseDegree : OpenCurveClasses v →ₜ* Multiplicative ℤ where
  toMonoidHom := QuotientGroup.lift _ IdeleClassGroup.degree (interiorUnitClasses_le_degreeZero v)
  continuous_toFun := continuous_coinduced_dom.2 IdeleClassGroup.continuous_degree

@[simp]
theorem openCurveBaseDegree_mk (a : IdeleClassGroup k K) :
    openCurveBaseDegree v (toOpenCurveClasses v a) = IdeleClassGroup.degree a := rfl

/-- The continuous inclusion of a local factor followed by passage to classes. -/
def openCurveLocal (w : Place k K) : w.adicCompletionˣ →ₜ* OpenCurveClasses v where
  toMonoidHom := (toOpenCurveClasses v).comp (IdeleClassGroup.mk.comp (IdeleGroup.placeIdele w))
  continuous_toFun := QuotientGroup.continuous_mk.comp
    (QuotientGroup.continuous_mk.comp (IdeleGroup.continuous_placeIdele w))

/-- At an interior place only the order of the local element matters. -/
theorem openCurveLocal_eq_of_order (i : I) (a b : (v i).adicCompletionˣ)
    (he : (IdeleGroup.localOrder (v i) a).toAdd = (IdeleGroup.localOrder (v i) b).toAdd) :
    openCurveLocal v (v i) a = openCurveLocal v (v i) b := by
  rw [← div_eq_one, ← map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply placeIdele_mem_interiorUnitClasses
  rw [← IdeleGroup.localOrder_eq_zero_iff, map_div, toAdd_div, he, sub_self]

/-- A choice of element of normalized order one. -/
def placeUniformizer (w : Place k K) : w.adicCompletionˣ :=
  RestrictedProduct.DiscreteValuation.chosenLocalOrderSection w.adicCompletion
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K w.heightOneSpectrum) 1

omit [HasPrincipalDivisors k K] in
@[simp]
theorem order_placeUniformizer (w : Place k K) :
    (IdeleGroup.localOrder w (placeUniformizer w)).toAdd = 1 :=
  RestrictedProduct.DiscreteValuation.localOrder_chosenLocalOrderSection w.adicCompletion
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K w.heightOneSpectrum) 1

/-- The divisor of a single interior point, in the unrestricted class group. -/
def openCurvePoint (i : I) : OpenCurveClasses v :=
  openCurveLocal v (v i) (placeUniformizer (v i))

theorem openCurvePoint_eq (i : I) (a : (v i).adicCompletionˣ)
    (ha : (IdeleGroup.localOrder (v i) a).toAdd = 1) :
    openCurvePoint v i = openCurveLocal v (v i) a :=
  openCurveLocal_eq_of_order v i _ _ ((order_placeUniformizer (v i)).trans ha.symm)

/-- A local element at an interior place contributes its order times the point. -/
theorem openCurveLocal_interior (i : I) (a : (v i).adicCompletionˣ) :
    openCurveLocal v (v i) a = openCurvePoint v i ^ (IdeleGroup.localOrder (v i) a).toAdd := by
  rw [openCurvePoint, ← map_zpow]
  apply openCurveLocal_eq_of_order
  rw [map_zpow, toAdd_zpow, order_placeUniformizer, smul_eq_mul, mul_one]

@[simp]
theorem openCurveBaseDegree_point (i : I) :
    (openCurveBaseDegree v (openCurvePoint v i)).toAdd = ((v i).deg : ℤ) := by
  change (IdeleGroup.degree (IdeleGroup.placeIdele (v i) (placeUniformizer (v i)))).toAdd = _
  rw [IdeleGroup.degree_placeIdele, order_placeUniformizer, one_mul]

/-- Evaluation on a point can be checked on any lift to the decomposition
group belonging to a uniformizer. -/
theorem openCurvePoint_map [Finite k] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    {B : Type*} (p : LocalClassFieldTheory.localAbsoluteAbelianProfinite K → B)
    (ρ : OpenCurveClasses v → B)
    (hρ : ∀ c, ρ (toOpenCurveClasses v c) = p (absoluteArtin k K c))
    (i : I) (b : B)
    (h : ∃ a : (v i).adicCompletionˣ, (IdeleGroup.localOrder (v i) a).toAdd = 1 ∧
      p (placeAbsoluteArtin (v i) a) = b) :
    ρ (openCurvePoint v i) = b := by
  obtain ⟨a, ha, he⟩ := h
  rw [openCurvePoint_eq v i a ha]
  exact (hρ (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) a))).trans he

end FunctionField.RayClass
