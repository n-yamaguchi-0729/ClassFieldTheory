/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianApproximation

/-! # Density for henselian idèles and their classes

Translate the product of the local unit groups to the idèle to be
approximated. Within each open coset the original field is dense. This
also gives density for index sets with infinitely many missing places. -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {I : Type*}
    (v : I → Place k K)

/-- The subgroup obtained by imposing the henselian condition at any
collection of places is dense in the entire idèle group. -/
theorem dense_henselianIdeles : Dense (henselianIdeles v : Set (IdeleGroup k K)) := by
  intro a
  let D := fun w : Place k K => w.adicCompletionIntegers.units
  let s (w : Place k K) : Set (D w) :=
    (fun x : D w => x.val * a w) ⁻¹'
      Set.range (Units.map (algebraMap K w.adicCompletion).toMonoidHom)
  have hs (w : Place k K) : Dense (s w) := by
    apply Dense.preimage (denseRange_placeCompletionUnits w)
    exact (isOpenMap_mul_right (a w)).comp (isOpen_localUnits w).isOpenMap_subtypeVal
  let i : (∀ w, D w) → IdeleGroup k K :=
    RestrictedProduct.structureMap
      (fun w : Place k K => w.adicCompletionˣ)
      (fun w => (D w : Set w.adicCompletionˣ)) Filter.cofinite
  have hi : Continuous i := RestrictedProduct.isEmbedding_structureMap.continuous
  have h1 : i 1 = 1 := by
    apply IdeleGroup.ext
    intro w
    rfl
  rw [mem_closure_iff]
  intro U hU ha
  have hd := dense_pi Set.univ (fun w _ => hs w)
  obtain ⟨b, hb, he⟩ := hd.exists_mem_open
    (hU.preimage (hi.mul (continuous_const (y := a)))) ⟨1, by
      change i 1 * a ∈ U
      rwa [h1, one_mul]⟩
  refine ⟨i b * a, he, ?_⟩
  intro w _
  obtain ⟨t, ht⟩ := hb w (Set.mem_univ _)
  change ((b w).val * a w : w.adicCompletionˣ).val ∈ separableClosure K w.adicCompletion
  dsimp only at ht
  rw [← ht]
  exact (separableClosure K w.adicCompletion).algebraMap_mem (t : K)

variable [HasPrincipalDivisors k K]

/-- Density descends to the quotient by interior units and principal idèles. -/
theorem dense_henselianOpenCurveClasses :
    Dense (henselianOpenCurveClasses v : Set (OpenCurveClasses v)) := by
  have hd := (surjective_openCurveIdele v).denseRange.comp
    (dense_henselianIdeles v).denseRange_subtypeVal (openCurveIdele v).continuous
  refine Dense.mono ?_ hd
  rintro _ ⟨a, rfl⟩
  exact ⟨_, a.property, rfl⟩

end FunctionField.RayClass
