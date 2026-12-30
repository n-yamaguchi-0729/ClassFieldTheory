/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocalEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusDivisors
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace

/-! # From idèles to divisors with modulus

An idèle determines a local class at each finite place. These classes
have finite support, and every finite family comes from an idèle. The
kernel is exactly the congruence subgroup for the finite modulus.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

local notation "V" => HeightOneSpectrum (𝓞 K)

open RayClass ClassFieldTheory

theorem finite_localSymbol (a : IdeleGroup K) :
    {v : V | localSymbol K I v (IdeleGroup.finiteComponent v a) ≠ 1}.Finite := by
  have hf := FiniteIdeleGroup.finite_nonLocalUnits (IdeleGroup.finiteCoordinates a)
  refine (hf.union (rayModulus K I).finitePart.support.finite_toSet).subset ?_
  intro v hv
  by_contra hh
  obtain ⟨ha, hm⟩ := not_or.mp hh
  apply hv
  rw [localSymbol_eq_one_iff, Finsupp.notMem_support_iff.mp hm, rayLocalHigherUnitGroup_zero]
  exact not_not.mp ha

/-- The finite divisor with modulus represented by an idèle. -/
def modulusDivisor : IdeleGroup K →* modulusDivisors K I where
  toFun a := ⟨fun v => localSymbol K I v (IdeleGroup.finiteComponent v a),
    finite_localSymbol K I a⟩
  map_one' := Subtype.ext (funext fun v =>
    map_one ((localSymbol K I v).comp (IdeleGroup.finiteComponent v)))
  map_mul' a b := Subtype.ext (funext fun v =>
    map_mul ((localSymbol K I v).comp (IdeleGroup.finiteComponent v)) a b)

@[simp]
theorem modulusAt_divisor (v : V) (a : IdeleGroup K) :
    modulusAt K I v (modulusDivisor K I a) =
      localSymbol K I v (IdeleGroup.finiteComponent v a) := rfl

@[simp]
theorem modulusDivisor_principal (x : Kˣ) :
    modulusDivisor K I (IdeleGroup.principalIdele K x) = diag K I x :=
  Subtype.ext (funext fun v => localSymbol_principal K I v x)

@[simp]
theorem modulusDivisor_finitePlace (v : V) (x : (v.adicCompletion K)ˣ) :
    modulusDivisor K I (IdeleGroup.finitePlaceIdele v x) =
      modulusPoint K I v (localSymbol K I v x) := by
  apply Subtype.ext
  funext w
  change modulusAt K I w (modulusDivisor K I (IdeleGroup.finitePlaceIdele v x)) =
    modulusAt K I w (modulusPoint K I v (localSymbol K I v x))
  rw [modulusAt_divisor]
  by_cases h : w = v
  · subst w
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_same, modulusAt_point]
  · rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w x h,
      modulusAt_point_of_ne K I h, map_one]

theorem modulusDivisor_surjective : Function.Surjective (modulusDivisor K I) := by
  classical
  intro a
  have hf := (mem_modulusDivisors K I _).mp a.property
  have he := prod_modulusPoint_eq K I a hf.toFinset
    (fun v h => not_ne_iff.mp fun hv => h (hf.mem_toFinset.mpr hv))
  change a ∈ (modulusDivisor K I).range
  rw [← he]
  refine (modulusDivisor K I).range.prod_mem
    (t := hf.toFinset) (f := fun v => modulusPoint K I v (a.val v)) ?_
  intro v _
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (congruenceAt K I v) (a.val v)
  refine ⟨IdeleGroup.finitePlaceIdele v
    (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x)), ?_⟩
  rw [modulusDivisor_finitePlace, localSymbol_principal]
  exact congrArg (modulusPoint K I v) hx

theorem modulusDivisor_ker :
    (modulusDivisor K I).ker = (rayModulus K I).ideleCongruenceSubgroup := by
  ext a
  rw [MonoidHom.mem_ker, Modulus.mem_ideleCongruenceSubgroup_iff,
    Modulus.mem_infiniteCongruenceSubgroup_iff, mem_finiteCongruenceSubgroup_iff]
  constructor
  · intro h
    refine ⟨fun v hv => (Finset.notMem_empty v hv).elim, fun v => ?_⟩
    have he := congrArg (modulusAt K I v) h
    rw [modulusAt_divisor, map_one, localSymbol_eq_one_iff] at he
    exact he
  · rintro ⟨_, h⟩
    exact Subtype.ext (funext fun v => (localSymbol_eq_one_iff K I v _).mpr (h v))

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
