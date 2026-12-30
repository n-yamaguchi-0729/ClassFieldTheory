/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayClosure
public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricSequence

/-! # Integral fibres of the absolute decomposition group -/

public section

open AlgebraicCurve ClassFormation LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [HasPrincipalDivisors k K] (v : Place k K)

/-- Before imposing any modulus, the integral powers of Frobenius
in the abelianized decomposition group are represented by local elements
of the specified order. -/
theorem exists_local_of_degree_in_closure (g : localAbsoluteAbelianProfinite K)
    (hg : g ∈ (placeAbsoluteArtin v).range.topologicalClosure) (n : ℤ)
    (hn : absoluteAbelianDegree k K g = Multiplicative.ofAdd
      ((n * (v.extendConstants (algebraicClosure k K)).deg : ℤ) : ZHat)) :
    ∃ a : v.adicCompletionˣ, (IdeleGroup.localOrder v a).toAdd = n ∧
      placeAbsoluteArtin v a = g := by
  let d := (IdeleClassGroup.normalizedDegree (k := k) (K := K)).comp
    (IdeleClassGroup.mk.comp (IdeleGroup.placeIdele v))
  let r := (v.extendConstants (algebraicClosure k K)).deg
  have hr : (0 : ℤ) < r := by exact_mod_cast (fullConstant_placeDegree_pos v)
  have hd (x : v.adicCompletionˣ) :
      (d x).toAdd = (IdeleGroup.localOrder v x).toAdd * (r : ℤ) :=
    IdeleClassGroup.normalizedDegree_placeIdele v x
  have he : (d.ker : Set v.adicCompletionˣ) = v.adicCompletionIntegers.units := by
    ext x
    change (d x = 1) ↔ x ∈ v.adicCompletionIntegers.units
    have hd0 : d x = 1 ↔ (d x).toAdd = 0 := ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.ext h⟩
    rw [← IdeleGroup.localOrder_eq_zero_iff, hd0, hd, mul_eq_zero, or_iff_left hr.ne']
  have hcont : Continuous (placeAbsoluteArtin v) :=
    (absoluteArtin k K).continuous.comp
      (QuotientGroup.continuous_mk.comp (IdeleGroup.continuous_placeIdele v))
  have hc : IsClosed (d.ker.map (placeAbsoluteArtin v) :
      Set (localAbsoluteAbelianProfinite K)) := by
    have hcompact : IsCompact (d.ker : Set v.adicCompletionˣ) := he.symm ▸ isCompact_localUnits v
    exact (hcompact.image hcont).isClosed
  obtain ⟨π, hπ⟩ := localRayFactorOrder_surjective (0 : Modulus k K) v (Multiplicative.ofAdd 1)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ π
  rw [localRayFactorOrder_mk] at hπ
  have hpos : 0 < (d a).toAdd := by rw [hd, hπ]; simpa using hr
  have hδ (x : v.adicCompletionˣ) :
      (absoluteAbelianDegree k K (placeAbsoluteArtin v x)).toAdd = ((d x).toAdd : ZHat) := by
    rw [hd]
    exact congrArg Multiplicative.toAdd (absoluteAbelianDegree_placeIdele v x)
  obtain ⟨b, hb, hb'⟩ := integral_fiber_of_closed_image d (placeAbsoluteArtin v)
    (absoluteAbelianDegree k K) hδ hpos hc g hg (n * (r : ℤ)) (congrArg Multiplicative.toAdd hn)
  rw [hd] at hb
  exact ⟨b, mul_right_cancel₀ hr.ne' hb, hb'⟩

end FunctionField.RayClass
