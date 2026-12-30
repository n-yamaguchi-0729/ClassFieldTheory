/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPrincipalLocal
public import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite
public import Nyll.SchemeTheory.RingTheory.NormCongruence
public import Mathlib.RingTheory.Localization.NormTrace

/-! # Fraction-field norms of simultaneous principal units

If a finite free domain over a domain is localized at all its
maximal ideals, a fraction congruent to one at every localization
has norm congruent to one on the base. -/

@[expose] public section

noncomputable section

universe u

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Algebra DVR

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsDomain S]
    [Module.Finite R S] [Module.Free R S]
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]

theorem norm_field_algebraMap (w : S) :
    norm K (algebraMap S L w) = algebraMap R K (norm R w) := by
  have hi : Function.Injective (algebraMap R S) := by
    have h : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R S L] at h
    exact Function.Injective.of_comp h
  have : IsLocalization (algebraMapSubmonoid S R⁰) L :=
    EtaleFundamentalGroups.fractionField_isLocalization_of_algebraic R S L hi
  exact norm_localization R R⁰ (Rₘ := K) (Sₘ := L) w

theorem norm_mem_principal (I : Ideal R) (b : Lˣ)
    (hb : b ∈ principal L (I.map (algebraMap R S))) :
    Units.map (norm K (S := L)) b ∈ principal K I := by
  obtain ⟨v, hv, e⟩ := (mem_principal L _ b).mp hb
  refine (mem_principal K I _).mpr ⟨Units.map (norm R (S := S)) v,
    norm_sub_one_mem_of_sub_one_mem_map I _ hv, ?_⟩
  change algebraMap R K (norm R (v : S)) = norm K (b : L)
  rw [← e, norm_field_algebraMap (R := R) K L]

variable (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]
    [∀ p, Algebra (T p) L] [∀ p, IsScalarTower S (T p) L]

include T in
theorem norm_mem_principal_of_all (I : Ideal R) (b : Lˣ)
    (hb : ∀ p, b ∈ principal L (I.map (algebraMap R (T p)))) :
    Units.map (norm K (S := L)) b ∈ principal K I := by
  apply norm_mem_principal (S := S) K L I
  apply (Modification.mem_principal_iff_forall_localization T L _ b).mpr
  intro p
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact hb p

end AlgebraicGeometry.RingMilnor.BranchNorm
