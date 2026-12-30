/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianRayNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitIndex
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.NormLift

/-! # Norms of divisor classes with finite modulus

We transport the classical norm to the local presentation of the divisor
classes. Every boundary ideal admits an explicit compatible boundary ideal
upstairs, with order zero over every interior prime.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

open IdeleGroup

local notation "C" => Classes K U
local notation "B" => Classes L V
local notation "D" => BoundaryIdeal K U
local notation "E" => BoundaryIdeal L V

open RayClass

section Ideals

variable (I : Ideal (𝓞 K)) (J : Ideal (𝓞 L)) (hc : (rayModulus L J).NormCompatible (rayModulus K I))

/-- The norm in local divisor coordinates at compatible levels. -/
def modulusNorm : ModulusClasses L J →ₜ* ModulusClasses K I where
  toMonoidHom := (modulusRayEquiv K I).symm.toMonoidHom.comp
    ((rayClassNorm hc).comp (modulusRayEquiv L J).toMonoidHom)
  continuous_toFun := continuous_of_discreteTopology

omit [FiniteDimensional K L] in
@[simp]
theorem modulusRayEquiv_modulusNorm (a : ModulusClasses L J) :
    modulusRayEquiv K I (modulusNorm K L I J hc a) =
      rayClassNorm hc (modulusRayEquiv L J a) :=
  (modulusRayEquiv K I).apply_symm_apply _

omit [FiniteDimensional K L] in
@[simp]
theorem modulusNorm_idele (a : IdeleGroup L) :
    modulusNorm K L I J hc (QuotientGroup.mk (modulusDivisor L J a)) =
      QuotientGroup.mk (modulusDivisor K I (IdeleGroup.norm K L a)) := by
  apply (modulusRayEquiv K I).injective
  rw [modulusRayEquiv_modulusNorm, modulusRayEquiv_mk, modulusRayEquiv_mk]
  exact rayClassNorm_mk_idele hc a

variable (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hi : ∀ v ∈ U, ¬ I ≤ v.asIdeal)
    (hj : ∀ w ∈ V, ¬ J ≤ w.asIdeal)

theorem modulusNorm_reduction (a : B) :
    modulusNorm K L I J hc (modulusReduction L V J hJ hj a) =
      modulusReduction K U I hI hi (classNorm K L U V h a) := by
  obtain ⟨x, rfl⟩ := surjective_fromIdele L V a
  rw [modulusReduction_idele, classNorm_fromIdele, modulusReduction_idele, modulusNorm_idele]

theorem modulusNorm_henselianReduction (a : henselianClasses L V) :
    modulusNorm K L I J hc (henselianModulusReduction L V J hJ hj a) =
      henselianModulusReduction K U I hI hi (henselianNorm K L U V h a) :=
  modulusNorm_reduction K L U V h I J hc hI hJ hi hj a.val

end Ideals

/-- The norm-compatible depth upstairs is supported on the inverse image of the
downstairs support, even if the source curve has additional missing points. -/
def boundaryNormIdeal (I : D) : E := by
  let n := normLiftedModulus (L := L) (rayModulus K I.val)
  have hn : ∀ w ∈ V, n.finitePart w = 0 := fun w hw =>
    normLiftedModulus_finitePart_eq_zero _ w (boundaryIdeal_zero K U I _ (h w hw))
  exact ⟨modulusIdeal L n.finitePart, modulusIdeal_ne_bot L _,
    modulusIdeal_supported L V n.finitePart hn⟩

omit [FiniteDimensional K L] in
theorem boundaryNormIdeal_exponent (I : D) (w : HeightOneSpectrum (𝓞 L)) :
    multiplicity w.asIdeal (boundaryNormIdeal K L U V h I).val =
      if multiplicity (finitePlaceBelow (K := K) w).asIdeal I.val = 0 then 0 else
        w.asIdeal.ramificationIdx (𝓞 K) *
          (multiplicity (finitePlaceBelow (K := K) w).asIdeal I.val - 1) + 1 := by
  change multiplicity w.asIdeal
    (modulusIdeal L (normLiftedModulus (L := L) (rayModulus K I.val)).finitePart) = _
  rw [multiplicity_modulusIdeal, normLiftedModulus_finitePart_apply, rayModulus_finitePart]

theorem boundaryNormIdeal_compatible (I : D) :
    (rayModulus L (boundaryNormIdeal K L U V h I).val).NormCompatible (rayModulus K I.val) := by
  let m := rayModulus K I.val
  change (rayModulus L (modulusIdeal L (normLiftedModulus (L := L) m).finitePart)).NormCompatible m
  rw [rayModulus_modulusIdeal]
  exact ⟨(normLiftedModulus_normCompatible (L := L) m).1,
    fun v hv => (Finset.notMem_empty v hv).elim⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
