/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Norm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.UnitCriterion
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.LocalNormBound
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.OnePlaceBaseNorm

/-! # Principal units at finite places on an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "A" => Classes K U
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)

/-- Image of the depth-one units of one completion. -/
def localPrincipal (v : V) : Subgroup A :=
  (localHigherUnitClassSubgroup v 1).map q

theorem localPrincipal_eq_bot (v : V) (hv : v ∈ U) : localPrincipal K U v = ⊥ := by
  rw [localPrincipal, Subgroup.map_eq_bot_iff, fromIdeleClass_ker]
  exact le_trans (Subgroup.map_mono
    (ClassFieldTheory.rayLocalHigherUnitGroup_antitone v zero_le_one))
    (localUnits_le K U v hv)

/-- A ramified, possibly non-Galois, extension carries principal
units into the principal units at the place below. -/
theorem localPrincipal_le_comap_classNorm
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (T : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ T, finitePlaceBelow (K := K) w ∈ U) (w : HeightOneSpectrum (𝓞 L)) :
    localPrincipal L T w ≤ (localPrincipal K U (finitePlaceBelow (K := K) w)).comap
        (classNorm K L U T h).toMonoidHom := by
  let v := finitePlaceBelow (K := K) w
  let W : {w : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) w = v} := ⟨w, rfl⟩
  let : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v W).toAlgebra
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  change classNorm K L U T h (fromIdeleClass L T (IdeleGroup.finitePlaceIdeleClass W.val x)) ∈
    localPrincipal K U v
  rw [classNorm_fromIdeleClass, IdeleGroup.ideleClassNorm_finitePlaceIdeleClass_eq_normUnits
    v W x]
  exact ⟨_, ⟨_, localHigherUnitGroup_le_norm_preimage_of_depth
    K L v W (n := 1) (m := 1) (by simp only [tsub_self, mul_zero,
        Order.lt_one_iff]) hx, rfl⟩, rfl⟩

/-- Principal units at all missing finite places. -/
def wildUnits : Subgroup A := ⨆ v : V, localPrincipal K U v

theorem wildUnits_le_iff (H : Subgroup A) :
    wildUnits K U ≤ H ↔ ∀ v : V, localHigherUnitClassSubgroup v 1 ≤ H.comap q := by
  simp only [wildUnits, localPrincipal, iSup_le_iff, Subgroup.map_le_iff_le_comap]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
