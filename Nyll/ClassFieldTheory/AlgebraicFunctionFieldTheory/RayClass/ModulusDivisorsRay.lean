/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsIdele

/-! # The full ray class group from local divisors

Taking the quotient first by local congruences and then by principal
functions gives the same group as taking the two quotients in the
opposite order. The comparison preserves every idèle representative.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    (m : Modulus k K)

theorem diag_range :
    (diag m).range = (IdeleGroup.principalSubgroup k K).map (modulusDivisor m) := by
  change _ = (IdeleGroup.principalIdele k K).range.map _
  rw [MonoidHom.map_range]
  exact congrArg MonoidHom.range (MonoidHom.ext (modulusDivisor_principal m)).symm

/-- The class of the divisor represented by an idèle. -/
def toModulusClasses : IdeleGroup k K →* ModulusClasses m :=
  (QuotientGroup.mk' (diag m).range).comp (modulusDivisor m)

theorem toModulusClasses_surjective : Function.Surjective (toModulusClasses m) :=
  (QuotientGroup.mk'_surjective _).comp (modulusDivisor_surjective m)

theorem toModulusClasses_ker : (toModulusClasses m).ker =
    congruenceSubgroup m ⊔ IdeleGroup.principalSubgroup k K := by
  rw [toModulusClasses, ← MonoidHom.comap_ker, QuotientGroup.ker_mk', diag_range,
    Subgroup.comap_map_eq, modulusDivisor_ker, sup_comm]

/-- The idèlic presentation of the divisor class group with modulus. -/
def modulusClassesOfIdeles :
    (IdeleGroup k K ⧸ (congruenceSubgroup m ⊔ IdeleGroup.principalSubgroup k K)) ≃*
      ModulusClasses m :=
  QuotientGroup.liftEquiv _ (toModulusClasses_surjective m) (toModulusClasses_ker m).symm

@[simp]
theorem modulusClassesOfIdeles_mk (a : IdeleGroup k K) :
    modulusClassesOfIdeles m (QuotientGroup.mk a) =
      QuotientGroup.mk (modulusDivisor m a) := rfl

/-- The full ray group with both relations imposed at once on idèles. -/
def rayClassGroupEquivIdeleQuotient :
    RayClassGroup m ≃*
      (IdeleGroup k K ⧸ (congruenceSubgroup m ⊔ IdeleGroup.principalSubgroup k K)) := by
  let f := (QuotientGroup.mk' (rayClassSubgroup m)).comp IdeleClassGroup.mk
  have hs : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp IdeleClassGroup.mk_surjective
  refine (QuotientGroup.liftEquiv _ hs ?_).symm
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', rayClassSubgroup,
    Subgroup.comap_map_eq, IdeleClassGroup.mk, QuotientGroup.ker_mk']

@[simp]
theorem rayClassGroupEquivIdeleQuotient_mk_mk (a : IdeleGroup k K) :
    rayClassGroupEquivIdeleQuotient m (QuotientGroup.mk (IdeleClassGroup.mk a)) =
      QuotientGroup.mk a :=
  (rayClassGroupEquivIdeleQuotient m).apply_symm_apply (QuotientGroup.mk a)

/-- The divisor classes with modulus coincide with the complete ray
class group, retaining the degree part. -/
def modulusRayEquiv : ModulusClasses m ≃* RayClassGroup m :=
  (modulusClassesOfIdeles m).symm.trans (rayClassGroupEquivIdeleQuotient m).symm

@[simp]
theorem modulusRayEquiv_symm_mk (a : IdeleGroup k K) :
    (modulusRayEquiv m).symm (QuotientGroup.mk (IdeleClassGroup.mk a)) =
      QuotientGroup.mk (modulusDivisor m a) := by
  change modulusClassesOfIdeles m (rayClassGroupEquivIdeleQuotient m
    (QuotientGroup.mk (IdeleClassGroup.mk a))) = _
  rw [rayClassGroupEquivIdeleQuotient_mk_mk, modulusClassesOfIdeles_mk]

@[simp]
theorem modulusRayEquiv_mk (a : IdeleGroup k K) :
    modulusRayEquiv m (QuotientGroup.mk (modulusDivisor m a)) =
      QuotientGroup.mk (IdeleClassGroup.mk a) :=
  (modulusRayEquiv m).eq_symm_apply.mp (modulusRayEquiv_symm_mk m a).symm

theorem modulusRayEquiv_localSymbol (v : Place k K) (x : v.adicCompletionˣ) :
    modulusRayEquiv m (QuotientGroup.mk (modulusPoint m v (localSymbol m v x))) =
      QuotientGroup.mk (IdeleClassGroup.mk (IdeleGroup.placeIdele v x)) := by
  rw [← modulusDivisor_placeIdele, modulusRayEquiv_mk]

/-- The local class of a rational function goes to the ray class of
the corresponding idèle supported at that place. -/
theorem modulusRayEquiv_point (v : Place k K) (x : Kˣ) :
    modulusRayEquiv m (QuotientGroup.mk (modulusPoint m v (QuotientGroup.mk x))) =
      QuotientGroup.mk (IdeleClassGroup.mk (IdeleGroup.placeIdele v
        (Units.map (algebraMap K v.adicCompletion) x))) := by
  rw [← localSymbol_principal m v, modulusRayEquiv_localSymbol]

end FunctionField.RayClass
