/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Classes
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.FiniteNormArithmetic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.StandardNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.OnePlaceBaseNorm

/-! # Norms between arithmetic curve groups -/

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

include h in
/-- A finite extension preserves the interior unit relations whenever
each interior place upstairs lies above an interior place downstairs.
Ramified and non-Galois extensions are allowed. -/
theorem norm_mem_interiorUnits (a : IdeleGroup L) (ha : a ∈ interiorUnits L V) :
    IdeleGroup.norm K L a ∈ interiorUnits K U := by
  obtain ⟨hi, hf, hb⟩ := (mem_interiorUnits L V a).mp ha
  apply (mem_interiorUnits K U _).mpr
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousMulEquiv.piUnits.injective
    rw [map_one]
    funext v
    change infiniteComponent v (IdeleGroup.norm K L a) = 1
    rw [infiniteComponent_norm_eq_prod]
    apply Finset.prod_eq_one
    intro w _
    rw [infiniteComponent_apply, hi, map_one]
    exact map_one _
  · intro v
    apply (FiniteIdeleGroup.localOrder_eq_zero_iff v
      (finiteComponent v (IdeleGroup.norm K L a))).mp
    rw [finiteComponentOrder_norm]
    apply Finset.sum_eq_zero
    intro w _
    have hw := (FiniteIdeleGroup.localOrder_eq_zero_iff w.val (finiteComponent w.val a)).mpr
      (hf w.val)
    rw [hw, mul_zero]
  · intro v hv
    rw [finiteComponent_norm_eq_prod]
    apply Finset.prod_eq_one
    intro w _
    rw [hb w.val (fun hw => hv (w.property ▸ h w.val hw))]
    exact map_one _

include h in
theorem norm_mem_interiorUnitClasses (a : IdeleClassGroup L) (ha : a ∈ interiorUnitClasses L V) :
    ideleClassNorm K L a ∈ interiorUnitClasses K U := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨_, norm_mem_interiorUnits K L U V h x hx, (ideleClassNorm_mk K L x).symm⟩

/-- Pushforward by the ordinary continuous idèle-class norm. -/
def classNorm (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U) : B →ₜ* C where
  toMonoidHom := QuotientGroup.map (interiorUnitClasses L V) (interiorUnitClasses K U)
    (ideleClassNorm K L) (fun {a} ha => norm_mem_interiorUnitClasses K L U V h a ha)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (NumberField.IdeleClassGroup.norm_continuous K L))

@[simp]
theorem classNorm_fromIdeleClass (a : IdeleClassGroup L) :
    classNorm K L U V h (fromIdeleClass L V a) = fromIdeleClass K U (ideleClassNorm K L a) := rfl

@[simp]
theorem classNorm_fromIdele (a : IdeleGroup L) :
    classNorm K L U V h (fromIdele L V a) = fromIdele K U (IdeleGroup.norm K L a) := by
  change classNorm K L U V h (fromIdeleClass L V (toStandardClass L a)) = _
  rw [classNorm_fromIdeleClass, ideleClassNorm_mk]
  rfl

theorem classNorm_range :
    (classNorm K L U V h).toMonoidHom.range =
      (ideleClassNorm K L).range.map (fromIdeleClass K U).toMonoidHom := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_fromIdeleClass L V b
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨fromIdeleClass L V x, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
