/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisors
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsCompletion

/-! # The idèle description of divisors with modulus

A completed component specifies a unique local class represented by a
rational function. The kernel of the product of these maps is the full
ray congruence subgroup, before quotienting by principal idèles.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve Filter

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (m : Modulus k K)

theorem finite_localSymbol (a : IdeleGroup k K) :
    {v | localSymbol m v (a v) ≠ 1}.Finite := by
  change ∀ᶠ v in cofinite, localSymbol m v (a v) = 1
  filter_upwards [IdeleGroup.eventually_mem_localUnits a, m.support.eventually_cofinite_notMem]
    with v hv hm
  rw [localSymbol_eq_one_iff, Finsupp.notMem_support_iff.mp hm, localHigherUnitGroup_zero]
  exact hv

/-- The finite divisor represented by an idèle, including the unit
data along the modulus. -/
def modulusDivisor : IdeleGroup k K →* modulusDivisors m where
  toFun a := ⟨fun v => localSymbol m v (a v), (mem_modulusDivisors m _).mpr
    (finite_localSymbol m a)⟩
  map_one' := Subtype.ext (funext fun v => map_one (localSymbol m v))
  map_mul' a b := Subtype.ext (funext fun v => map_mul (localSymbol m v) (a v) (b v))

@[simp]
theorem modulusAt_divisor (v : Place k K) (a : IdeleGroup k K) :
    modulusAt m v (modulusDivisor m a) = localSymbol m v (a v) := rfl

@[simp]
theorem modulusDivisor_principal [HasPrincipalDivisors k K] (x : Kˣ) :
    modulusDivisor m (IdeleGroup.principalIdele k K x) = diag m x :=
  Subtype.ext (funext fun v => localSymbol_principal m v x)

@[simp]
theorem modulusDivisor_placeIdele (v : Place k K) (x : v.adicCompletionˣ) :
    modulusDivisor m (IdeleGroup.placeIdele v x) = modulusPoint m v (localSymbol m v x) := by
  apply Subtype.ext
  funext w
  change localSymbol m w (IdeleGroup.component w (IdeleGroup.placeIdele v x)) =
    modulusAt m w (modulusPoint m v (localSymbol m v x))
  by_cases h : w = v
  · subst w
    rw [IdeleGroup.component_placeIdele_same, modulusAt_point]
  · rw [IdeleGroup.component_placeIdele_of_ne v w x h, map_one, modulusAt_point_of_ne m h]

theorem modulusDivisor_surjective : Function.Surjective (modulusDivisor m) := by
  classical
  intro a
  have hf := (mem_modulusDivisors m _).mp a.property
  have he := prod_modulusPoint_eq m a hf.toFinset
    (fun v h => not_ne_iff.mp fun hv => h (hf.mem_toFinset.mpr hv))
  change a ∈ (modulusDivisor m).range
  rw [← he]
  refine (modulusDivisor m).range.prod_mem
    (t := hf.toFinset) (f := fun v => modulusPoint m v (a.val v)) ?_
  intro v _
  obtain ⟨x, hx⟩ := localSymbol_surjective m v (a.val v)
  exact ⟨IdeleGroup.placeIdele v x, (modulusDivisor_placeIdele m v x).trans
    (congrArg (modulusPoint m v) hx)⟩

theorem modulusDivisor_ker : (modulusDivisor m).ker = congruenceSubgroup m := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro h v
    have he := congrArg (modulusAt m v) h
    rw [modulusAt_divisor, map_one, localSymbol_eq_one_iff] at he
    exact he
  · exact fun h => Subtype.ext (funext fun v => (localSymbol_eq_one_iff m v _).mpr (h v))

/-- Divisors with modulus are exactly the idèles modulo local congruences. -/
def modulusDivisorsOfIdeles : (IdeleGroup k K ⧸ congruenceSubgroup m) ≃*
    modulusDivisors m :=
  QuotientGroup.liftEquiv _ (modulusDivisor_surjective m) (modulusDivisor_ker m).symm

@[simp]
theorem modulusDivisorsOfIdeles_mk (a : IdeleGroup k K) :
    modulusDivisorsOfIdeles m (QuotientGroup.mk a) = modulusDivisor m a := rfl

end FunctionField.RayClass
