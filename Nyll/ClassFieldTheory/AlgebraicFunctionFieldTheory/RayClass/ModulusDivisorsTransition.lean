/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsProduct

/-! # Reduction of divisor classes to a smaller modulus

Lowering the exponents commutes with the comparison to completed
local classes, the idèle presentation and the ray class quotient.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {m n p : Modulus k K}
    (h : n ≤ m)

/-- Reduction of the local quotient of rational functions. -/
def mapModulusLocal (v : Place k K) : (Kˣ ⧸ congruenceAt m v) →* (Kˣ ⧸ congruenceAt n v) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (congruenceAt_antitone h v)

@[simp]
theorem mapModulusLocal_mk (v : Place k K) (x : Kˣ) :
    mapModulusLocal h v (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

theorem mapModulusLocal_surjective (v : Place k K) :
    Function.Surjective (mapModulusLocal h v) := by
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  exact ⟨QuotientGroup.mk x, rfl⟩

/-- Reduction of the completed local quotient. -/
def mapCompletedLocal (v : Place k K) : RayLocalFactor m v →* RayLocalFactor n v :=
  QuotientGroup.map _ _ (MonoidHom.id _) (localHigherUnitGroup_antitone v (h v))

@[simp]
theorem mapCompletedLocal_mk (v : Place k K) (x : v.adicCompletionˣ) :
    mapCompletedLocal h v (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

theorem localCompletedEquiv_map (v : Place k K) (x : Kˣ ⧸ congruenceAt m v) :
    localCompletedEquiv n v (mapModulusLocal h v x) =
      mapCompletedLocal h v (localCompletedEquiv m v x) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rfl

@[simp]
theorem mapModulusLocal_localSymbol (v : Place k K) (x : v.adicCompletionˣ) :
    mapModulusLocal h v (localSymbol m v x) = localSymbol n v x := by
  apply (localCompletedEquiv n v).injective
  rw [localCompletedEquiv_map, localCompletedEquiv_localSymbol,
    localCompletedEquiv_localSymbol, mapCompletedLocal_mk]

/-- Coordinatewise reduction of finitely supported local divisors. -/
def mapModulusDivisors : modulusDivisors m →* modulusDivisors n where
  toFun a := ⟨fun v => mapModulusLocal h v (a.val v), by
    apply (mem_modulusDivisors n _).mpr
    refine ((mem_modulusDivisors m _).mp a.property).subset ?_
    intro v hv ha
    exact hv (by rw [ha, map_one])⟩
  map_one' := Subtype.ext (funext fun v => map_one (mapModulusLocal h v))
  map_mul' a b := Subtype.ext (funext fun v =>
    map_mul (mapModulusLocal h v) (a.val v) (b.val v))

@[simp]
theorem mapModulusDivisors_apply (a : modulusDivisors m) (v : Place k K) :
    (mapModulusDivisors h a).val v = mapModulusLocal h v (a.val v) := rfl

@[simp]
theorem mapModulusDivisors_divisor (a : IdeleGroup k K) :
    mapModulusDivisors h (modulusDivisor m a) = modulusDivisor n a :=
  Subtype.ext (funext fun v => mapModulusLocal_localSymbol h v _)

@[simp]
theorem mapModulusDivisors_point (v : Place k K) (x : Kˣ ⧸ congruenceAt m v) :
    mapModulusDivisors h (modulusPoint m v x) = modulusPoint n v (mapModulusLocal h v x) := by
  obtain ⟨y, rfl⟩ := localSymbol_surjective m v x
  rw [← modulusDivisor_placeIdele, mapModulusDivisors_divisor, modulusDivisor_placeIdele,
    mapModulusLocal_localSymbol]

theorem mapModulusDivisors_surjective : Function.Surjective (mapModulusDivisors h) := by
  intro b
  obtain ⟨a, rfl⟩ := modulusDivisor_surjective n b
  exact ⟨_, mapModulusDivisors_divisor h a⟩

@[simp]
theorem mapModulusDivisors_refl (a : modulusDivisors m) :
    mapModulusDivisors le_rfl a = a := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  exact mapModulusDivisors_divisor le_rfl x

@[simp]
theorem mapModulusDivisors_trans (g : p ≤ n) (a : modulusDivisors m) :
    mapModulusDivisors g (mapModulusDivisors h a) = mapModulusDivisors (g.trans h) a := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  rw [mapModulusDivisors_divisor, mapModulusDivisors_divisor, mapModulusDivisors_divisor]

/-- At a completed place the divisor transition is also the reduction
of the completed quotient. -/
theorem modulusRestrictedProductEquiv_map_apply (a : modulusDivisors m) (v : Place k K) :
    modulusRestrictedProductEquiv n (mapModulusDivisors h a) v =
      mapCompletedLocal h v (modulusRestrictedProductEquiv m a v) := by
  rw [modulusRestrictedProductEquiv_apply, mapModulusDivisors_apply, localCompletedEquiv_map,
    modulusRestrictedProductEquiv_apply]

variable [HasPrincipalDivisors k K]

@[simp]
theorem mapModulusDivisors_diag (x : Kˣ) :
    mapModulusDivisors h (diag m x) = diag n x := rfl

/-- Reduction descends through the diagonal principal subgroup. -/
def mapModulusClasses : ModulusClasses m →* ModulusClasses n :=
  QuotientGroup.map _ _ (mapModulusDivisors h) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)

@[simp]
theorem mapModulusClasses_mk (a : modulusDivisors m) :
    mapModulusClasses h (QuotientGroup.mk a) = QuotientGroup.mk (mapModulusDivisors h a) :=
  rfl

@[simp]
theorem mapModulusClasses_idele (a : IdeleGroup k K) :
    mapModulusClasses h (toModulusClasses m a) = toModulusClasses n a :=
  congrArg (QuotientGroup.mk' _) (mapModulusDivisors_divisor h a)

theorem mapModulusClasses_surjective : Function.Surjective (mapModulusClasses h) := by
  intro b
  obtain ⟨a, rfl⟩ := toModulusClasses_surjective n b
  exact ⟨_, mapModulusClasses_idele h a⟩

@[simp]
theorem mapModulusClasses_refl (a : ModulusClasses m) :
    mapModulusClasses le_rfl a = a := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective m a
  exact mapModulusClasses_idele le_rfl x

@[simp]
theorem mapModulusClasses_trans (g : p ≤ n) (a : ModulusClasses m) :
    mapModulusClasses g (mapModulusClasses h a) = mapModulusClasses (g.trans h) a := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective m a
  rw [mapModulusClasses_idele, mapModulusClasses_idele, mapModulusClasses_idele]

/-- The canonical transition on ray groups keeps the idèle class representative. -/
def rayClassTransition : RayClassGroup m →* RayClassGroup n :=
  QuotientGroup.map _ _ (MonoidHom.id _) (rayClassSubgroup_antitone h)

@[simp]
theorem rayClassTransition_mk (x : IdeleClassGroup k K) :
    rayClassTransition h (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

/-- The divisor comparison is natural in the modulus. -/
theorem modulusRayEquiv_map (a : ModulusClasses m) :
    modulusRayEquiv n (mapModulusClasses h a) =
      rayClassTransition h (modulusRayEquiv m a) := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective m a
  rw [mapModulusClasses_idele]
  change modulusRayEquiv n (QuotientGroup.mk (modulusDivisor n x)) =
    rayClassTransition h (modulusRayEquiv m (QuotientGroup.mk (modulusDivisor m x)))
  rw [modulusRayEquiv_mk, modulusRayEquiv_mk, rayClassTransition_mk]

theorem mapModulusClasses_modulusRayEquiv_symm (a : RayClassGroup m) :
    mapModulusClasses h ((modulusRayEquiv m).symm a) =
      (modulusRayEquiv n).symm (rayClassTransition h a) := by
  apply (modulusRayEquiv n).injective
  rw [modulusRayEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end FunctionField.RayClass
