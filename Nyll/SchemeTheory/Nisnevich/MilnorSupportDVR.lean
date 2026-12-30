/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportLocalOpen
import Nyll.SchemeTheory.RingTheory.Etale.UnramifiedDedekind
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import StacksFrontier.RingTheory.Smooth.Normal

/-! # Pointed étale charts of discrete valuation rings

An affine local chart lifting the closed point with its original residue
field is itself a DVR. Its maximal ideal is extended from the base and
the induced map of residue fields is an isomorphism.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

/-- A local étale chart with the same residue field and ramification index one. -/
structure Chart (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] where
  /-- The ring of the chart. -/
  S : Type u
  /-- The commutative ring structure of the chart. -/
  [ring : CommRing S]
  /-- The chart is a domain. -/
  [domain : IsDomain S]
  /-- The chart is a DVR. -/
  [dvr : IsDiscreteValuationRing S]
  /-- The map from the base. -/
  f : R →+* S
  /-- The base map preserves the closed point. -/
  [localHom : IsLocalHom f]
  /-- The map of spectra is étale. -/
  [etale : Etale (Spec.map (CommRingCat.ofHom f))]
  /-- The base embeds in the chart. -/
  injective : Function.Injective f
  /-- The maximal ideal is extended. -/
  maximalIdeal_map : (maximalIdeal R).map f = maximalIdeal S
  /-- Every residue class comes from the base. -/
  residue_surjective : Function.Surjective (ResidueField.map f)

attribute [instance] Chart.ring Chart.domain Chart.dvr Chart.localHom Chart.etale

variable {R S : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (σ : S →+* ResidueField R)

private theorem surjective_residue_map [IsLocalHom f] (hσ : σ.comp f = IsLocalRing.residue R) :
    Function.Surjective (ResidueField.map f) := by
  have hs : Function.Surjective σ := by
    intro x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨f r, RingHom.congr_fun hσ r⟩
  have := IsLocalHom.of_surjective σ hs
  intro y
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (σ s)
  refine ⟨IsLocalRing.residue R r, ?_⟩
  apply (ResidueField.map σ).injective
  rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
  exact congrArg _ ((RingHom.congr_fun hσ r).trans hr)

/-- Local étale extensions lifting the residue map are unramified DVRs. -/
theorem pointed_dvr [Etale (Spec.map (CommRingCat.ofHom f))]
    (hσ : σ.comp f = IsLocalRing.residue R) :
    ∃ (_ : IsDomain S) (_ : IsDiscreteValuationRing S) (_ : IsLocalHom f),
      Function.Injective f ∧ (maximalIdeal R).map f = maximalIdeal S ∧
        Function.Surjective (ResidueField.map f) := by
  let := f.toAlgebra
  have : Algebra.Etale R S := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (inferInstance : Etale (Spec.map (CommRingCat.ofHom f))))
  have : IsDomain S := (IsNormalRing.of_isLocalRing
    (Algebra.isNormalRing_of_smooth R S (IsNormalRing.of_isIntegrallyClosed R))).1
  have : IsDedekindDomain S := IsDedekindDomain.of_essFiniteType_formallyUnramified R S
  have : IsLocalHom f := by
    refine ⟨fun a ha => isUnit_of_map_unit (IsLocalRing.residue R) a ?_⟩
    rw [← hσ]
    exact ha.map σ
  have : IsLocalHom (algebraMap R S) := (inferInstance : IsLocalHom f)
  have hi : Function.Injective f := FaithfulSMul.algebraMap_injective R S
  have hm : (maximalIdeal R).map f = maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := R)
  have hn : ¬ IsField S := by
    rw [isField_iff_maximalIdeal_eq, ← hm]
    exact Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field R)
  exact ⟨inferInstance, ((IsDiscreteValuationRing.TFAE S hn).out 3 1).mp
    (inferInstance : IsDedekindDomain S), inferInstance, hi, hm, surjective_residue_map f σ hσ⟩

/-- Shrink a pointed étale neighbourhood to a local chart. -/
theorem exists_chart {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R)) [Etale p]
    (x : Spec (.of (ResidueField R)) ⟶ Y)
    (hx : x ≫ p = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    ∃ (C : Chart R) (j : Spec (.of C.S) ⟶ Y),
      IsOpenImmersion j ∧ j ≫ p = Spec.map (CommRingCat.ofHom C.f) := by
  obtain ⟨T, _, j, hj, hy⟩ := exists_local_open p (x (closedPoint (ResidueField R)))
  have hr : Set.range x ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (closedPoint (ResidueField R))]
    exact hy
  obtain ⟨a, ha : Spec.map a = j ≫ p⟩ := Spec.homEquiv.symm.surjective (j ≫ p)
  obtain ⟨b, hb : Spec.map b = IsOpenImmersion.lift j x hr⟩ :=
    Spec.homEquiv.symm.surjective (IsOpenImmersion.lift j x hr)
  have he : Etale (Spec.map (CommRingCat.ofHom a.hom)) := by
    change Etale (Spec.map a)
    rw [ha]
    infer_instance
  have hc : b.hom.comp a.hom = IsLocalRing.residue R := by
    have : Spec.map (a ≫ b) = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
      rw [Spec.map_comp, ha, hb, ← Category.assoc, IsOpenImmersion.lift_fac, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  obtain ⟨_, _, _, hi, hm, hs⟩ := pointed_dvr a.hom b.hom hc
  exact ⟨⟨T, a.hom, hi, hm, hs⟩, j, hj, ha.symm⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
