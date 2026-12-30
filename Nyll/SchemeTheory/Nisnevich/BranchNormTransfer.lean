/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormCharacters
public import Nyll.SchemeTheory.Nisnevich.BranchNormField
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchProduct

/-! # Local terms of a norm character

A character with a prescribed modulus on a discretely valued
field induces local characters at all factors of a finite free
semilocal extension. Each has the extended modulus, and their
sum is the character of the field norm. At an unramified factor
with unchanged residue field the character pulls back to the
original one. -/

@[expose] public section

noncomputable section

universe u v

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Module Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]
    [∀ p, IsDomain (T p)] [∀ p, IsDiscreteValuationRing (T p)]
    [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R S] [Module.Free R S]
    [Finite (MaximalSpectrum S)] [∀ p, IsLocalHom (algebraMap R (T p))]
    (hinj : ∀ p, Function.Injective (algebraMap R (T p)))
    (I : Ideal R) (hi : I ≠ ⊥) (ho : I ≠ ⊤)

local notation "J" q:max => I.map (algebraMap R (T q))

open DVR Additive

variable [IsDomain S] (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    [∀ q, Algebra (T q) L] [∀ q, IsFractionRing (T q) L] [∀ q, IsScalarTower S (T q) L]

local notation "ν" => Units.map (norm K (S := L))
local notation "g" => Units.map (RingHom.toMonoidHom (algebraMap K L))

include hi ho hinj in
theorem exists_norm_characters {C : Type v} [AddCommGroup C] (χ : Additive Kˣ →+ C)
    (hχ : ∀ a : Kˣ, a ∈ principal K I → χ (ofMul a) = 0) :
    ∃ ψ : MaximalSpectrum S → Additive Lˣ →+ C,
      (∀ p (b : Lˣ), b ∈ principal L (J p) → ψ p (ofMul b) = 0) ∧
      (∀ b : Lˣ, (∑ᶠ p, ψ p (ofMul b)) = χ (ofMul ((ν) b))) ∧
      ∀ p, (maximalIdeal R).map (algebraMap R (T p)) = maximalIdeal (T p) →
        Function.Surjective (ResidueField.map (algebraMap R (T p))) →
          ∀ a : Kˣ, ψ p (ofMul ((g) a)) = χ (ofMul a) := by
  let φ := χ.comp (Units.map (norm K (S := L))).toAdditive
  have hφ (b : Lˣ) (hb : ∀ p, b ∈ principal L (J p)) : φ (ofMul b) = 0 :=
    hχ _ (norm_mem_principal_of_all K L T I b hb)
  obtain ⟨ψ, hψ, e, he⟩ := exists_local_characters T L
    (Modification.pairwise_branch_valuations T L) (fun p => J p)
    (fun p => (Ideal.map_eq_bot_iff_of_injective (hinj p)).not.mpr hi) φ hφ
  refine ⟨ψ, hψ, fun b => e (ofMul b), ?_⟩
  intro p hm hs a
  obtain ⟨b, hb, hu, hv⟩ := exists_pointed_norm_lift T hinj I hi ho p hm hs K L a
  refine (he p _ b hb hu).trans ?_
  change χ (ofMul ((ν) b)) = χ (ofMul a)
  rw [← sub_eq_zero, ← map_sub, ← ofMul_div]
  exact hχ _ hv

end AlgebraicGeometry.RingMilnor.BranchNorm
