/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianPowers
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdealClass
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Openness of the henselian norm group

If all local coordinates of a base idèle are algebraic, scalar extension
is henselian at every place. Norm after this scalar extension raises the
idèle to the extension degree. The resulting powers supply a neighbourhood
of the identity even when additional points have been omitted upstairs.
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

omit [Algebra K L] [FiniteDimensional K L] in
private theorem scalar_algebraic {F E : Type*} [Field F] [Field E] [Algebra K F] [Algebra L E]
    (φ : F →+* E) {x : F} (hx : IsAlgebraic K x) : IsAlgebraic L (φ x) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  exact ((hx.restrictScalars ℚ).algHom φ.toRatAlgHom).tower_top L

/-- Scalar extension respects the algebraic conditions whenever every
omitted place upstairs lies over an omitted place downstairs. -/
theorem extension_mem_henselianIdeles
    (hv : ∀ w, finitePlaceBelow (K := K) w ∈ U → w ∈ V)
    (a : IdeleGroup K) (ha : a ∈ henselianIdeles K U) :
    extension K L a ∈ henselianIdeles L V := by
  obtain ⟨hi, hf⟩ := (mem_henselianIdeles K U a).mp ha
  apply (mem_henselianIdeles L V _).mpr
  constructor
  · intro w
    rw [extension_infiniteComponent]
    let v := infinitePlaceBelow (K := K) w
    have : w.val.LiesOver v.val := ⟨rfl⟩
    exact scalar_algebraic K L (AbsoluteValue.Completion.map v.val w.val) (hi v)
  · intro w hw
    rw [extension_finiteComponent]
    let v := finitePlaceBelow (K := K) w
    exact scalar_algebraic K L (finitePlaceAdicCompletionMap K L v ⟨w, rfl⟩)
      (hf v (mt (hv w) hw))

local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (henselianNorm K L U V h))

theorem henselianNorm_range_of_power (hU : Uᶜ.Finite) (c : henselianCoordinates K U)
    (hc : c.val ∈ powerCoordinates K U (Module.finrank K L)) :
    fromHenselianCoordinates K U hU c ∈ N := by
  obtain ⟨a, ha, he⟩ := exists_henselianIdele_pow K U _ Module.finrank_pos hU c hc
  have hb := extension_mem_henselianIdeles K L ∅ V (fun _ hx => hx.elim) a ha
  refine ⟨fromHenselianIdele L V ⟨_, hb⟩, Subtype.ext ?_⟩
  change classNorm K L U V h (fromIdele L V (extension K L a)) =
    fromCoordinates K U hU c.val
  have hn : IdeleGroup.norm K L (extension K L a) = a ^ Module.finrank K L :=
    NumberField.IdeleGroup.norm_fieldInclusion K L a
  rw [classNorm_fromIdele, hn, ← he, ← map_pow, fromCoordinates_apply]

include h in
theorem isOpen_henselianNorm_range (hU : Uᶜ.Finite) :
    IsOpen (N : Set (henselianClasses K U)) := by
  let S : Set (henselianCoordinates K U) :=
    Subtype.val ⁻¹' (powerCoordinates K U (Module.finrank K L) : Set (Coordinates K U))
  have hs : IsOpen S :=
    (isOpen_powerCoordinates K U _ Module.finrank_pos hU).preimage continuous_subtypeVal
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : henselianClasses K U))
  refine Filter.mem_of_superset ((isOpenMap_fromHenselianCoordinates K U hU S hs).mem_nhds
    ⟨1, (powerCoordinates K U (Module.finrank K L)).one_mem, map_one _⟩) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact henselianNorm_range_of_power K L U V h hU c hc

/-- Every henselian class which is a norm in the complete group
already admits a henselian norm representative. -/
theorem comap_classNorm_range (hU : Uᶜ.Finite) (hV : Vᶜ.Finite) :
    (classNorm K L U V h).toMonoidHom.range.comap (henselianClasses K U).subtype = N := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have hclosed : IsClosed (N : Set (henselianClasses K U)) :=
      (⟨N, isOpen_henselianNorm_range K L U V h hU⟩ :
        OpenSubgroup (henselianClasses K U)).isClosed
    change x ∈ (N : Set (henselianClasses K U))
    rw [← hclosed.closure_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      Set.mem_preimage]
    change classNorm K L U V h y = x.val at hy
    rw [← hy]
    refine closure_mono ?_ (mem_closure_image (classNorm K L U V h).continuous.continuousAt
      (dense_henselianClasses L V hV y))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
