/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianRay
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusTopology

/-! # Henselian classes and divisors with finite modulus

A nonzero ideal that is the unit ideal on the open curve gives a
continuous quotient of its henselian classes. Real places have no sign
condition in this presentation. The maps are natural for inclusions
of ideals and agree on all idèle representatives.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

variable (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (h : ∀ v ∈ U, ¬ I ≤ v.asIdeal)

local notation "C" => Classes K U
local notation "H" => henselianClasses K U
local notation "m" => rayModulus K I

include hI h in
theorem rayModulus_zero_on_open (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ U) :
    (m).finitePart v = 0 :=
  Finsupp.notMem_support_iff.mp (mt (mem_rayModulus_support_iff K I hI v).mp (h v hv))

local notation "r" => rayModulus_zero_on_open K U I hI h

/-- Specialize a complete class to the divisor class group of a finite modulus. -/
def modulusReduction : C →ₜ* ModulusClasses K I where
  toMonoidHom := (modulusRayEquiv K I).symm.toMonoidHom.comp
    (boundaryReduction K U m r).toMonoidHom
  continuous_toFun := (modulusRayContinuousEquiv K I).symm.continuous.comp
    (boundaryReduction K U m r).continuous

@[simp]
theorem modulusReduction_idele (a : IdeleGroup K) :
    modulusReduction K U I hI h (fromIdele K U a) = QuotientGroup.mk (modulusDivisor K I a) :=
  modulusRayEquiv_symm_mk K I a

theorem isQuotientMap_modulusReduction : IsQuotientMap (modulusReduction K U I hI h) :=
  (modulusRayContinuousEquiv K I).symm.toHomeomorph.isQuotientMap.comp
    (isQuotientMap_boundaryReduction K U m r)

theorem modulusReduction_ker :
    (modulusReduction K U I hI h).toMonoidHom.ker =
      (m).congruenceSubgroup.map (fromIdeleClass K U).toMonoidHom :=
  (MonoidHom.ker_mulEquiv_comp _ (modulusRayEquiv K I).symm).trans
    (boundaryReduction_ker K U m r)

/-- The map to the finite divisor level, restricted to henselian classes. -/
def henselianModulusReduction : H →ₜ* ModulusClasses K I where
  toMonoidHom := (modulusReduction K U I hI h).toMonoidHom.comp (H).subtype
  continuous_toFun := (modulusReduction K U I hI h).continuous.comp continuous_subtypeVal

theorem henselianModulusReduction_apply (a : H) :
    henselianModulusReduction K U I hI h a = modulusReduction K U I hI h a.val := rfl

@[simp]
theorem henselianModulusReduction_idele (a : henselianIdeles K U) :
    henselianModulusReduction K U I hI h (fromHenselianIdele K U a) =
      QuotientGroup.mk (modulusDivisor K I a) :=
  modulusReduction_idele K U I hI h a

theorem henselianModulusReduction_ker :
    (henselianModulusReduction K U I hI h).toMonoidHom.ker =
      henselianRayRelations K U m := by
  change ((modulusReduction K U I hI h).toMonoidHom.comp (H).subtype).ker = _
  rw [← MonoidHom.comap_ker, modulusReduction_ker, comap_rayCongruenceSubgroup]

variable (hU : Uᶜ.Finite)

include hU in
theorem isQuotientMap_henselianModulusReduction :
    IsQuotientMap (henselianModulusReduction K U I hI h) :=
  (modulusRayContinuousEquiv K I).symm.toHomeomorph.isQuotientMap.comp
    (isQuotientMap_henselianBoundaryReduction K U m r hU)

include hU in
theorem surjective_henselianModulusReduction :
    Function.Surjective (henselianModulusReduction K U I hI h) :=
  (isQuotientMap_henselianModulusReduction K U I hI h hU).surjective

/-- Divisor classes with modulus computed entirely in henselian coordinates. -/
def henselianModulusEquiv :
    (H ⧸ henselianRayRelations K U m) ≃ₜ* ModulusClasses K I :=
  (henselianRayEquiv K U m r hU).trans (modulusRayContinuousEquiv K I).symm

@[simp]
theorem henselianModulusEquiv_mk (a : H) :
    henselianModulusEquiv K U I hI h hU (QuotientGroup.mk a) =
      henselianModulusReduction K U I hI h a :=
  congrArg (modulusRayEquiv K I).symm (henselianRayEquiv_mk K U m r hU a)

@[simp]
theorem henselianModulusEquiv_symm_idele (a : henselianIdeles K U) :
    (henselianModulusEquiv K U I hI h hU).symm (QuotientGroup.mk (modulusDivisor K I a)) =
      QuotientGroup.mk (fromHenselianIdele K U a) := by
  apply (henselianModulusEquiv K U I hI h hU).symm_apply_eq.mpr
  rw [henselianModulusEquiv_mk, henselianModulusReduction_idele]

variable {J : Ideal (𝓞 K)} (k : I ≤ J) (hJ : J ≠ ⊥) (h' : ∀ v ∈ U, ¬ J ≤ v.asIdeal)

theorem mapModulusClasses_reduction (a : C) :
    mapModulusClasses K I k hI (modulusReduction K U I hI h a) =
      modulusReduction K U J hJ h' a := by
  obtain ⟨x, rfl⟩ := surjective_fromIdele K U a
  rw [modulusReduction_idele, modulusReduction_idele, mapModulusClasses_mk,
    mapModulusDivisors_divisor]

theorem mapModulusClasses_henselianReduction (a : H) :
    mapModulusClasses K I k hI (henselianModulusReduction K U I hI h a) =
      henselianModulusReduction K U J hJ h' a :=
  mapModulusClasses_reduction K U I hI h k hJ h' a.val

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
