/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.KroneckerWeber.GlobalCompositumLocalizationEmbedding
public import Nyll.ClassFieldTheory.KroneckerWeber.GlobalPadicPrimePowInertiaBound
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.LocalizationRamificationGroups
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring

/-!
# The fixed-conductor local inertia bound for the auxiliary compositum

At each chosen ramified prime, the localization of the single global
compositum embeds in the common local cyclotomic field whose `p`-power part
is exactly the exponent selected from `L`.  The arbitrary-coprime local
bound therefore gives the sharp factor `φ(p^e)`.
-/

@[expose] public section

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The cardinality of the valuation-theoretic inertia group of the fixed
global compositum at its synchronized place above `p`.  Naming this natural
number keeps the completion/localization type out of later declaration
types. -/
noncomputable def kroneckerWeberGlobalCompositumValuationInertiaCard
    (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) : ℕ := by
  let M := kroneckerWeberCompositumField L
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let vK := Rat.AbsoluteValue.padic p.val
  let hw := HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
    vK wM (rationalPadicAbsoluteValue_nonarchimedean p.val)
  exact Nat.card
    (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
      (HilbertRamification.absoluteValueExtensionValuationSubring
        vK wM hw))

/-- The exact local factor used in the global product estimate. -/
theorem kroneckerWeberGlobalCompositumValuationInertiaCard_le
    (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    kroneckerWeberGlobalCompositumValuationInertiaCard (L := L) p hp ≤
      Nat.totient
        (p.val ^ kroneckerWeberLocalRamificationExponent (L := L) p) := by
  let M := kroneckerWeberCompositumField L
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let r := kroneckerWeberLocalCompositumCoprimePart (L := L) p
  let e := kroneckerWeberLocalRamificationExponent (L := L) p
  have hpr : Nat.Coprime p.val r :=
    kroneckerWeberLocalCompositumCoprimePart_coprime (L := L) p
  have hi :=
    kroneckerWeberGlobalCompositumLocalizationEmbedding (L := L) p hp
  change Nonempty
    (globalPadicLocalizationCyclotomicAlgHom p.val M wM
      (r * p.val ^ e)) at hi
  let i : globalPadicLocalizationCyclotomicAlgHom p.val M wM
      (r * p.val ^ e) := Classical.choice hi
  rw [kroneckerWeberGlobalCompositumValuationInertiaCard]
  exact globalPadicInertia_natCard_le_coprimeCyclotomicPrimePowTotient
    p.val M wM r e hpr i

end KroneckerWeber

end
