/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusIdele

/-! # Ray classes and divisors with modulus in dimension one

The quotient of the finite sum of rational local terms by the diagonal
rational functions is the ray class group without infinite conditions.
The equivalence is specified on arbitrary idèles in both directions.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

open RayClass ClassFieldTheory

theorem diag_range :
    (diag K I).range = (IdeleGroup.principalSubgroup K).map (modulusDivisor K I) := by
  change _ = (IdeleGroup.principalIdele K).range.map _
  rw [MonoidHom.map_range]
  exact congrArg MonoidHom.range (MonoidHom.ext (modulusDivisor_principal K I)).symm

/-- The map from idèles to divisor classes with prescribed finite modulus. -/
def toModulusClasses : IdeleGroup K →* ModulusClasses K I :=
  (QuotientGroup.mk' (diag K I).range).comp (modulusDivisor K I)

theorem toModulusClasses_surjective : Function.Surjective (toModulusClasses K I) :=
  (QuotientGroup.mk'_surjective _).comp (modulusDivisor_surjective K I)

theorem toModulusClasses_ker : (toModulusClasses K I).ker =
    (rayModulus K I).ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K := by
  rw [toModulusClasses, ← MonoidHom.comap_ker, QuotientGroup.ker_mk', diag_range,
    Subgroup.comap_map_eq, modulusDivisor_ker, sup_comm]

/-- Idèlic presentation of the divisor class group with modulus. -/
def modulusClassesOfIdeles :
    (IdeleGroup K ⧸ ((rayModulus K I).ideleCongruenceSubgroup ⊔
      IdeleGroup.principalSubgroup K)) ≃* ModulusClasses K I :=
  QuotientGroup.liftEquiv _ (toModulusClasses_surjective K I) (toModulusClasses_ker K I).symm

@[simp]
theorem modulusClassesOfIdeles_mk (a : IdeleGroup K) :
    modulusClassesOfIdeles K I (QuotientGroup.mk a) =
      QuotientGroup.mk (modulusDivisor K I a) := rfl

/-- Divisor classes with modulus on the number ring are the ordinary ray
classes with finite modulus and no condition on signs. -/
def modulusRayEquiv : ModulusClasses K I ≃* RayClassGroup (rayModulus K I) :=
  (modulusClassesOfIdeles K I).symm.trans
    (rayClassGroupEquivIdeleQuotient (rayModulus K I)).symm

@[simp]
theorem modulusRayEquiv_symm_mk (a : IdeleGroup K) :
    (modulusRayEquiv K I).symm (QuotientGroup.mk (IdeleGroup.toStandardClass K a)) =
      QuotientGroup.mk (modulusDivisor K I a) := by
  change modulusClassesOfIdeles K I (rayClassGroupEquivIdeleQuotient (rayModulus K I)
    (QuotientGroup.mk' _ (IdeleGroup.toStandardClass K a))) = _
  rw [rayClassGroupEquivIdeleQuotient_mk_mk]
  rfl

@[simp]
theorem modulusRayEquiv_mk (a : IdeleGroup K) :
    modulusRayEquiv K I (QuotientGroup.mk (modulusDivisor K I a)) =
      QuotientGroup.mk (IdeleGroup.toStandardClass K a) :=
  (modulusRayEquiv K I).eq_symm_apply.mp (modulusRayEquiv_symm_mk K I a).symm

/-- A rational local symbol maps to the ray class of the idèle supported at its prime. -/
theorem modulusRayEquiv_point (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    modulusRayEquiv K I (QuotientGroup.mk (modulusPoint K I v (QuotientGroup.mk x))) =
      QuotientGroup.mk (IdeleGroup.toStandardClass K (IdeleGroup.finitePlaceIdele v
        (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x)))) := by
  rw [← modulusRayEquiv_mk, modulusDivisor_finitePlace, localSymbol_principal]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
