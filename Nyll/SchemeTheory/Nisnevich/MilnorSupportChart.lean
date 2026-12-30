/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDVR
public import Nyll.SchemeTheory.Nisnevich.UniqueLifts

/-! # Excision data for pointed charts of discrete valuation rings -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

namespace Chart

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (C : Chart R)

/-- Over a field point of the closed fibre the lift is unique. -/
theorem existsUnique_lift {L : Type u} [Field L] (a : R →+* L)
    (ha : maximalIdeal R ≤ RingHom.ker a) :
    ∃! b : C.S →+* L, b.comp C.f = a := by
  let e := RingEquiv.ofBijective (ResidueField.map C.f)
    ⟨(ResidueField.map C.f).injective, C.residue_surjective⟩
  let d : ResidueField R →+* L := Ideal.Quotient.lift _ a ha
  let b := (d.comp e.symm.toRingHom).comp (IsLocalRing.residue C.S)
  have hb : b.comp C.f = a := by
    ext r
    change d (e.symm (IsLocalRing.residue C.S (C.f r))) = a r
    rw [← ResidueField.map_residue]
    exact congrArg d (e.symm_apply_apply (IsLocalRing.residue R r))
  refine ⟨b, hb, fun c hc => ?_⟩
  have h : ∀ t : C.S →+* L, t.comp C.f = a → maximalIdeal C.S ≤ RingHom.ker t := by
    intro t ht
    rw [← C.maximalIdeal_map, Ideal.map_le_iff_le_comap]
    intro r hr
    exact (RingHom.congr_fun ht r).trans (ha hr)
  ext s
  obtain ⟨z, hz⟩ := C.residue_surjective (IsLocalRing.residue C.S s)
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
  rw [ResidueField.map_residue] at hz
  have hs : C.f r - s ∈ maximalIdeal C.S := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hz, sub_self]
  have ht : ∀ t : C.S →+* L, t.comp C.f = a → a r = t s := by
    intro t h'
    have hm := h t h' hs
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hm
    exact (RingHom.congr_fun h' r).symm.trans hm
  exact (ht c hc).symm.trans (ht b hb)

variable (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

theorem uniqueFieldLifts :
    UniqueFieldLifts (Spec.map (CommRingCat.ofHom C.f))
      (Set.range (Spec.map (CommRingCat.ofHom (algebraMap R F))))ᶜ := by
  rw [range_SpecMap_fractionField_of_dvr]
  intro L _ x hx
  obtain ⟨a, ha : Spec.map a = x⟩ := Spec.homEquiv.symm.surjective x
  subst x
  have he : PrimeSpectrum.comap a.hom (closedPoint L) = closedPoint R := by
    exact not_not.mp (hx (Set.mem_range_self (f := Spec.map a) (closedPoint L)))
  have h : maximalIdeal R ≤ RingHom.ker a.hom := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot]
    exact (congrArg PrimeSpectrum.asIdeal he).symm.le
  obtain ⟨b, hb, hu⟩ := C.existsUnique_lift a.hom h
  refine ⟨Spec.map (CommRingCat.ofHom b), ?_, fun y hy => ?_⟩
  · change Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom C.f) = Spec.map a
    rw [← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom hb)
  obtain ⟨c, hc : Spec.map c = y⟩ := Spec.homEquiv.symm.surjective y
  subst y
  rw [← Spec.map_comp] at hy
  exact congrArg Spec.map (congrArg CommRingCat.ofHom
    (hu c.hom (congrArg CommRingCat.Hom.hom (Spec.map_injective hy))))

theorem preimage_puncture (t : Spec (.of C.S))
    (ht : Spec.map (CommRingCat.ofHom C.f) t ∈
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap R F)))) :
    t ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap C.S (FractionRing C.S)))) := by
  rw [range_SpecMap_fractionField_of_dvr] at ht ⊢
  intro he
  rw [he] at ht
  exact ht (IsLocalRing.comap_closedPoint C.f)

/-- The induced extension on the puncture. -/
def fractionMap : F →+* FractionRing C.S := IsFractionRing.map C.injective

theorem fractionMap_apply (a : R) :
    C.fractionMap F (algebraMap R F a) = algebraMap C.S (FractionRing C.S) (C.f a) := by
  unfold fractionMap IsFractionRing.map
  rw [IsLocalization.map_eq]

end Chart

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
