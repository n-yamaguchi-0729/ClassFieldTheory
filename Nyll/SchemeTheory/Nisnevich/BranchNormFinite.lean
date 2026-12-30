/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormTransfer
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchField
public import Mathlib.LinearAlgebra.FreeModule.PID
import StacksFrontier.AlgebraicGeometry.SemilocalFibre.Basic

/-! # Branch transfer for a finite algebra equipped with field embeddings

A finite semilocal algebra of an integral curve is naturally given
with embeddings into a common field of fractions. Here we recover
the scalar towers and apply the local norm calculation in that setting. -/

@[expose] public section

noncomputable section

universe u v

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Module Algebra Stacks.RingTheory.SemilocalModuleFinite

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]
    [∀ p, IsDomain (T p)] [∀ p, IsDiscreteValuationRing (T p)]
    [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R S]
    [∀ p, IsLocalHom (algebraMap R (T p))]
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [∀ q, Algebra (T q) L] [∀ q, IsFractionRing (T q) L]
    [∀ q, IsScalarTower S (T q) L]

open DVR Additive

include T in
theorem fractionRing_of_factor [IsDomain S] (p : MaximalSpectrum S) : IsFractionRing S L := by
  have e : ((T p)⁰).comap (algebraMap S (T p)) = S⁰ := by
    ext s
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero,
      map_ne_zero_iff _ (IsLocalization.injective (T p) p.asIdeal.primeCompl_le_nonZeroDivisors)]
  have h : IsLocalization (((T p)⁰).comap (algebraMap S (T p))) L :=
    IsLocalization.localization_localization_isLocalization_of_has_all_units
      p.asIdeal.primeCompl ((T p)⁰) L (fun _ h => h.mem_nonZeroDivisors)
  rw [e] at h
  exact h

variable (g : K →+* L) (hi : Function.Injective (algebraMap S L))
    (hc : ∀ r, algebraMap S L (algebraMap R S r) = g (algebraMap R K r))
    (I : Ideal R) (hI : I ≠ ⊥) (ho : I ≠ ⊤)

local notation "J" q:max => I.map (algebraMap R (T q))

include hi hc hI ho in
theorem exists_norm_characters_of_finite {C : Type v} [AddCommGroup C] (χ : Additive Kˣ →+ C)
    (hχ : ∀ a : Kˣ, a ∈ principal K I → χ (ofMul a) = 0) :
    letI := g.toAlgebra
    ∃ ψ : MaximalSpectrum S → Additive Lˣ →+ C,
      (∀ p (b : Lˣ), b ∈ principal L (J p) → ψ p (ofMul b) = 0) ∧
      (∀ b : Lˣ, (∑ᶠ p, ψ p (ofMul b)) = χ (ofMul (Units.map (norm K (S := L)) b))) ∧
      ∀ p, (maximalIdeal R).map (algebraMap R (T p)) = maximalIdeal (T p) →
        Function.Surjective (ResidueField.map (algebraMap R (T p))) →
          ∀ a : Kˣ, ψ p (ofMul (Units.map g.toMonoidHom a)) = χ (ofMul a) := by
  let := g.toAlgebra
  let := (g.comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun a => (hc a).symm
  have := finite_maximalSpectrum_of_moduleFinite_of_isLocalRing R S
  have : IsDomain S := Function.Injective.isDomain _ hi
  obtain ⟨p, hp⟩ := Ideal.exists_maximal S
  have : IsFractionRing S L := fractionRing_of_factor T L ⟨p, hp⟩
  have hinj : Function.Injective (algebraMap R S) := by
    intro a b h
    exact IsFractionRing.injective R K (g.injective
      ((hc a).symm.trans ((congrArg (algebraMap S L) h).trans (hc b))))
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  have hj (q : MaximalSpectrum S) : Function.Injective (algebraMap R (T q)) := by
    rw [IsScalarTower.algebraMap_eq R S (T q)]
    exact (IsLocalization.injective (T q) q.asIdeal.primeCompl_le_nonZeroDivisors).comp hinj
  exact exists_norm_characters T hj I hI ho K L χ hχ

end AlgebraicGeometry.RingMilnor.BranchNorm
