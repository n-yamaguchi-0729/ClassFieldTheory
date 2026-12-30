/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeTrace

/-! # Dense subfields and discrete valuations

Restriction to a dense subfield leaves both the value group and the
residue field unchanged. In particular a dense subfield of a discretely
valued field carries the same discrete valuation. -/

public section

namespace ValuationTheory.Henselian

open IsLocalRing

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    (hd : DenseRange (algebraMap K L))

include hd

/-- A dense subfield has the full value group, as a subgroup of the given
target of the valuation. -/
theorem valueGroup_comap_of_denseRange :
    MonoidWithZeroHom.valueGroup (.ofClass
      ((Valued.v : Valuation L Γ).comap (algebraMap K L))) =
      MonoidWithZeroHom.valueGroup (.ofClass (Valued.v : Valuation L Γ)) := by
  apply SetLike.coe_injective
  apply Set.image_injective.mpr (Units.val_injective (α := Γ))
  rw [MonoidWithZeroHom.valueGroup_eq_range, MonoidWithZeroHom.valueGroup_eq_range]
  exact congrArg (fun s : Set Γ => s \ {0}) (range_valuation_comap_of_denseRange hd)

/-- Restriction to a dense subfield preserves rank-one discreteness. -/
theorem isRankOneDiscrete_comap_of_denseRange
    [(Valued.v : Valuation L Γ).IsRankOneDiscrete] :
    ((Valued.v : Valuation L Γ).comap (algebraMap K L)).IsRankOneDiscrete where
  exists_generator_lt_one' := by
    obtain ⟨γ, hγ, hlt⟩ := Valuation.IsRankOneDiscrete.exists_generator_lt_one
      (Valued.v : Valuation L Γ)
    exact ⟨γ, hγ.trans (valueGroup_comap_of_denseRange hd).symm, hlt⟩

/-- The restricted valuation ring on a dense subfield of a discretely
valued field is a discrete valuation ring. -/
theorem isDiscreteValuationRing_comap_of_denseRange
    [(Valued.v : Valuation L Γ).IsRankOneDiscrete] :
    IsDiscreteValuationRing ↥((Valued.v : Valuation L Γ).valuationSubring.comap
      (algebraMap K L)) := by
  have := isRankOneDiscrete_comap_of_denseRange hd
  exact Valuation.valuationSubring_isDiscreteValuationRing
    ((Valued.v : Valuation L Γ).comap (algebraMap K L))

/-- A dense subfield has the full residue field. -/
theorem bijective_residueFieldMap_comap_of_denseRange :
    Function.Bijective (ResidueField.map
      ((Valued.v : Valuation L Γ).valuationSubring.comapHom (algebraMap K L))) := by
  let v := (Valued.v : Valuation L Γ)
  let R := v.valuationSubring
  refine ⟨RingHom.injective _, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := residue_surjective z
  have ho : IsOpen {t : L | v t < 1} := by
    simpa only [Valuation.restrict_lt_one_iff, map_one] using
      Valued.isOpen_ball L (v.restrict 1)
  obtain ⟨a, ha⟩ := hd.exists_mem_open
    (ho.preimage (continuous_id.sub (continuous_const (y := (x : L)))))
    ⟨x, show v ((x : L) - x) < 1 by rw [sub_self, map_zero]; exact zero_lt_one⟩
  change v (algebraMap K L a - x) < 1 at ha
  have ha' : algebraMap K L a ∈ R := by
    rw [← sub_add_cancel (algebraMap K L a) (x : L)]
    exact R.add_mem _ _ ha.le x.property
  let b : R.comap (algebraMap K L) := ⟨a, ha'⟩
  refine ⟨residue _ b, ?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  exact ha

/-- The canonical residue field map to any intermediate field between a
dense subfield and the ambient field is bijective as well. -/
theorem bijective_residueFieldMap_intermediate_of_denseRange (E : IntermediateField K L) :
    Function.Bijective (ResidueField.map
      (((Valued.v : Valuation L Γ).valuationSubring.comap
        (algebraMap E L)).comapHom (algebraMap K E))) := by
  let V := (Valued.v : Valuation L Γ).valuationSubring
  let f := (V.comap (algebraMap E L)).comapHom (algebraMap K E)
  let g := V.comapHom (algebraMap E L)
  refine ⟨RingHom.injective _, ?_⟩
  intro x
  have h : Function.Bijective (ResidueField.map (g.comp f)) :=
    bijective_residueFieldMap_comap_of_denseRange hd
  rw [ResidueField.map_comp] at h
  obtain ⟨y, hy⟩ := h.2 (ResidueField.map g x)
  exact ⟨y, (ResidueField.map g).injective hy⟩

end ValuationTheory.Henselian
