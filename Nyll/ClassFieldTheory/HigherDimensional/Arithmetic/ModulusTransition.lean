/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusRay
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassModulusProjection

/-! # Change of ideal for the divisor presentation of ray classes

For an inclusion of nonzero ideals the local reduction maps commute
with the diagonal and the idèle presentation. The resulting map of
classes agrees with the classical projection of ray class groups.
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

variable {J : Ideal (𝓞 K)} (h : I ≤ J) (hI : I ≠ ⊥)

/-- Forget part of the congruence condition at a single prime. -/
def mapModulusLocal (v : V) : (Kˣ ⧸ congruenceAt K I v) →* (Kˣ ⧸ congruenceAt K J v) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (congruenceAt_mono K I h hI v)

@[simp]
theorem mapModulusLocal_mk (v : V) (x : Kˣ) :
    mapModulusLocal K I h hI v (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

@[simp]
theorem mapModulusLocal_localSymbol (v : V) (x : (v.adicCompletion K)ˣ) :
    mapModulusLocal K I h hI v (localSymbol K I v x) = localSymbol K J v x := by
  let q := QuotientGroup.map (rayLocalHigherUnitGroup v ((rayModulus K I).finitePart v))
    (rayLocalHigherUnitGroup v ((rayModulus K J).finitePart v)) (MonoidHom.id _)
    (rayLocalHigherUnitGroup_antitone v ((rayModulus_antitone K I h hI).1 v))
  have hc (a : Kˣ ⧸ congruenceAt K I v) :
      localCompletedEquiv K J v (mapModulusLocal K I h hI v a) =
        q (localCompletedEquiv K I v a) := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ a
    rfl
  apply (localCompletedEquiv K J v).injective
  rw [hc, localCompletedEquiv_localSymbol, localCompletedEquiv_localSymbol]
  rfl

/-- Coordinatewise reduction preserves finite support. -/
def mapModulusDivisors : modulusDivisors K I →* modulusDivisors K J where
  toFun a := ⟨fun v => mapModulusLocal K I h hI v (a.val v), by
    apply (mem_modulusDivisors K J _).mpr
    refine ((mem_modulusDivisors K I _).mp a.property).subset ?_
    intro v hv ha
    exact hv (by rw [ha, map_one])⟩
  map_one' := Subtype.ext (funext fun v => map_one (mapModulusLocal K I h hI v))
  map_mul' a b := Subtype.ext (funext fun v =>
    map_mul (mapModulusLocal K I h hI v) (a.val v) (b.val v))

@[simp]
theorem mapModulusDivisors_apply (a : modulusDivisors K I) (v : V) :
    (mapModulusDivisors K I h hI a).val v = mapModulusLocal K I h hI v (a.val v) := rfl

@[simp]
theorem mapModulusDivisors_diag (x : Kˣ) :
    mapModulusDivisors K I h hI (diag K I x) = diag K J x := rfl

@[simp]
theorem mapModulusDivisors_divisor (a : IdeleGroup K) :
    mapModulusDivisors K I h hI (modulusDivisor K I a) = modulusDivisor K J a :=
  Subtype.ext (funext fun v => mapModulusLocal_localSymbol K I h hI v _)

@[simp]
theorem mapModulusDivisors_point (v : V) (x : Kˣ ⧸ congruenceAt K I v) :
    mapModulusDivisors K I h hI (modulusPoint K I v x) =
      modulusPoint K J v (mapModulusLocal K I h hI v x) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have he := mapModulusDivisors_divisor K I h hI
    (IdeleGroup.finitePlaceIdele v (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K y)))
  rw [modulusDivisor_finitePlace, modulusDivisor_finitePlace,
    localSymbol_principal, localSymbol_principal] at he
  exact he

theorem mapModulusDivisors_surjective : Function.Surjective (mapModulusDivisors K I h hI) := by
  intro b
  obtain ⟨a, rfl⟩ := modulusDivisor_surjective K J b
  exact ⟨_, mapModulusDivisors_divisor K I h hI a⟩

/-- Transition on divisor classes for an inclusion of ideals. -/
def mapModulusClasses : ModulusClasses K I →* ModulusClasses K J :=
  QuotientGroup.map _ _ (mapModulusDivisors K I h hI) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)

@[simp]
theorem mapModulusClasses_mk (a : modulusDivisors K I) :
    mapModulusClasses K I h hI (QuotientGroup.mk a) =
      QuotientGroup.mk (mapModulusDivisors K I h hI a) := rfl

@[simp]
theorem mapModulusClasses_idele (a : IdeleGroup K) :
    mapModulusClasses K I h hI (toModulusClasses K I a) = toModulusClasses K J a :=
  congrArg (QuotientGroup.mk' _) (mapModulusDivisors_divisor K I h hI a)

theorem mapModulusClasses_surjective : Function.Surjective (mapModulusClasses K I h hI) := by
  intro b
  obtain ⟨a, rfl⟩ := toModulusClasses_surjective K J b
  exact ⟨_, mapModulusClasses_idele K I h hI a⟩

@[simp]
theorem mapModulusClasses_refl (a : ModulusClasses K I) :
    mapModulusClasses K I le_rfl hI a = a := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective K I a
  exact mapModulusClasses_idele K I le_rfl hI x

@[simp]
theorem mapModulusClasses_trans {L : Ideal (𝓞 K)} (k : J ≤ L) (hJ : J ≠ ⊥)
    (a : ModulusClasses K I) :
    mapModulusClasses K J k hJ (mapModulusClasses K I h hI a) =
      mapModulusClasses K I (h.trans k) hI a := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective K I a
  rw [mapModulusClasses_idele, mapModulusClasses_idele, mapModulusClasses_idele]

/-- Naturality of the divisor comparison for change of the finite modulus. -/
theorem modulusRayEquiv_map (a : ModulusClasses K I) :
    modulusRayEquiv K J (mapModulusClasses K I h hI a) =
      originalRayClassModulusProjection K (rayModulus_antitone K I h hI)
        (modulusRayEquiv K I a) := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective K I a
  rw [mapModulusClasses_idele]
  change modulusRayEquiv K J (QuotientGroup.mk (modulusDivisor K J x)) =
    originalRayClassModulusProjection K _ (modulusRayEquiv K I
      (QuotientGroup.mk (modulusDivisor K I x)))
  rw [modulusRayEquiv_mk, modulusRayEquiv_mk]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
