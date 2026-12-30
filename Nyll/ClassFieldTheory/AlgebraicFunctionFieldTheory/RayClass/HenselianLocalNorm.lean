/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNorm
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNormPolynomial
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.Separable
import Nyll.AlgebraicCurves.Foundations.CommutativeAlgebra.LocalRingHenselLiftUnique

/-! # Small henselian units are local norms

A primitive element of the global extension generates the local
extension by density. In particular the polynomial lifting argument
applies to the actual local norm even in wild characteristic. -/

public section

open AlgebraicCurve Filter Topology
open scoped AlgebraicCurve.Place WithZero

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L]

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsLocalRing_hensel_lift_unique
    in
private theorem adjoin_completion_of_primitive (w : Place k L) {x : L}
    (hx : IntermediateField.adjoin K {x} = ⊤) :
    IntermediateField.adjoin (w.restrict K).adicCompletion {algebraMap L w.adicCompletion x} =
      ⊤ := by
  have : IsScalarTower K (w.restrict K).adicCompletion w.adicCompletion :=
    IsScalarTower.of_algebraMap_eq fun t => by
      rw [IsScalarTower.algebraMap_apply K L w.adicCompletion]
      exact Place.adicCompletionComap_algebraMap_algebraMap K w t
  let y := algebraMap L w.adicCompletion x
  let S := IntermediateField.adjoin (w.restrict K).adicCompletion {y}
  have hi : IsIntegral (w.restrict K).adicCompletion y := IsIntegral.of_finite _ _
  apply IntermediateField.toSubalgebra_injective
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  apply AlgebraicCurve.Place.adjoin_adicCompletion_eq_top_of_denseSubset K w hi
  have hs : IntermediateField.adjoin K {x} ≤
      (S.restrictScalars K).comap (IsScalarTower.toAlgHom K L w.adicCompletion) := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ y)
  rw [hx] at hs
  exact fun t => hs (show t ∈ (⊤ : IntermediateField K L) from trivial)

variable [Algebra.IsSeparable K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

private theorem eventually_exists_integral_localNorm [Infinite K] (w : Place k L) :
    ∀ᶠ u : (w.restrict K).adicCompletion in 𝓝 1,
        ∃ y : w.adicCompletion, (IsIntegral K u → IsIntegral K y) ∧
          Algebra.norm (w.restrict K).adicCompletion y = u := by
  have : IsScalarTower K (w.restrict K).adicCompletion w.adicCompletion :=
    IsScalarTower.of_algebraMap_eq fun t => by
      rw [IsScalarTower.algebraMap_apply K L w.adicCompletion]
      exact Place.adicCompletionComap_algebraMap_algebraMap K w t
  let := Place.kw_ffgc_rankOne_adicCompletion (w.restrict K)
  let : NontriviallyNormedField (w.restrict K).adicCompletion :=
    Valued.toNontriviallyNormedField (w.restrict K).adicCompletion ℤᵐ⁰
  have := IdeleGroup.completionIsSeparable (K := K) w
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K L
  have hi : IsIntegral K (algebraMap L w.adicCompletion x) :=
    (IsIntegral.of_finite K x).algebraMap
  exact eventually_exists_integral_norm hi (Algebra.IsSeparable.isSeparable _ _)
    ((Field.primitive_element_iff_minpoly_natDegree_eq _ _).mp
      (adjoin_completion_of_primitive w hx))

variable [Finite k] [Algebra.EssFiniteType k K] (hd : Algebra.trdeg k K = 1)

include hd in
/-- Every sufficiently small henselian unit lifts to a henselian unit
under the completed norm of a finite separable extension. -/
theorem eventually_exists_henselian_localNorm (w : Place k L) :
    ∀ᶠ u : (w.restrict K).adicCompletionˣ in 𝓝 1,
        ∃ y : w.adicCompletionˣ,
          ((u : (w.restrict K).adicCompletion) ∈ separableClosure K (w.restrict K).adicCompletion →
            (y : w.adicCompletion) ∈ separableClosure L w.adicCompletion) ∧
          IdeleGroup.localNorm (K := K) w y = u := by
  obtain ⟨aRK, ht, hf⟩ :=
    ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hd
  obtain ⟨aRL, ht', hf'⟩ := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  have : Infinite (RatFunc k) := Infinite.of_injective _
    (IsFractionRing.injective (Polynomial k) (RatFunc k))
  have : Infinite K := Infinite.of_injective _ (algebraMap (RatFunc k) K).injective
  filter_upwards [(Units.continuous_val.tendsto 1).eventually
    (eventually_exists_integral_localNorm (K := K) w)] with u hu
  obtain ⟨y, hy, e⟩ := hu
  have hy0 : y ≠ 0 := Algebra.norm_ne_zero_iff.mp (e.trans_ne u.ne_zero)
  refine ⟨Units.mk0 y hy0, fun ha => ?_, Units.ext e⟩
  have hy' := hy (mem_separableClosure_iff.mp ha).isIntegral
  exact mem_separableClosure_iff.mpr (isSeparable_of_completion_isAlgebraic w
    (hy'.tower_top : IsIntegral L y).isAlgebraic)

end FunctionField.RayClass
