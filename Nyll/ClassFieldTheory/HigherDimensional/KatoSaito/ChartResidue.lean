/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Etale.Basic

/-! # Local algebra at a pointed étale chart -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {p : Ideal R} [p.IsPrime] (σ : S →+* p.ResidueField)
    (hσ : σ.comp (algebraMap R S) = algebraMap R p.ResidueField)

include hσ in
theorem ker_liesOver : (RingHom.ker σ).LiesOver p := by
  refine ⟨?_⟩
  change p = RingHom.ker (σ.comp (algebraMap R S))
  rw [hσ, Ideal.ker_algebraMap_residueField]

include hσ in
/-- A lift of a closed point with its original residue field induces
a surjection on the residue fields of the localized coordinate rings. -/
theorem chart_residue_surjective [p.IsMaximal]
    [(RingHom.ker σ).IsPrime] [(RingHom.ker σ).LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime (RingHom.ker σ))]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime (RingHom.ker σ))]
    [IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime (RingHom.ker σ)))] :
    Function.Surjective (ResidueField.map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime (RingHom.ker σ)))) := by
  have h : Function.Surjective σ := by
    intro y
    obtain ⟨r, hr⟩ := p.algebraMap_residueField_surjective y
    exact ⟨algebraMap R S r, (RingHom.congr_fun hσ r).trans hr⟩
  have : (RingHom.ker σ).IsMaximal := RingHom.ker_isMaximal_of_surjective σ h
  intro y
  obtain ⟨s, rfl⟩ := (RingHom.ker σ).algebraMap_residueField_surjective y
  obtain ⟨r, hr⟩ := p.algebraMap_residueField_surjective (σ s)
  refine ⟨algebraMap R p.ResidueField r, ?_⟩
  have he' : (algebraMap R S r - s) ∈ RingHom.ker σ := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (RingHom.congr_fun hσ r).trans hr
  have e := (Ideal.algebraMap_residueField_eq_zero (I := RingHom.ker σ)).mpr he'
  rw [map_sub, sub_eq_zero] at e
  refine Eq.trans ?_ e
  rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p),
    IsScalarTower.algebraMap_apply S (Localization.AtPrime (RingHom.ker σ)),
    ResidueField.algebraMap_eq, ResidueField.algebraMap_eq,
    ResidueField.map_residue, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- Étaleness gives ramification index one on localizations. -/
theorem chart_map_maximalIdeal [Algebra.Etale R S] (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))] :
    (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q) := by
  have : Algebra.EssFiniteType R (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp R S _
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp R _ _
  have : Algebra.FormallyUnramified R (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.comp R S _
  have : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.of_restrictScalars R _ _
  exact Algebra.FormallyUnramified.map_maximalIdeal

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
