/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerAlgEquivNaturality
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianLocalConductorComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidue
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicRamifiedArtin
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicUnramifiedArtin
public import Nyll.ClassFieldTheory.KroneckerWeber.RayClassComparison
public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicCharacterEquiv
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.FullModulus
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Rational
public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicField
public import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv

/-!
# Rational cyclotomic ray norm groups

For a positive integer `m`, the genuine idèle-class norm range of the
actual cyclotomic level `ℚ(μ_m)` is the rational ray congruence subgroup
modulo `(m)`.

The local input is the cyclotomic higher-unit calculation: at a rational prime
`q`, an
`m.factorization q`-th higher unit has trivial Artin action on every
prime-power cyclotomic part.  On the `q`-primary part this is the actual
multiplicative Lubin--Tate norm theorem; on every other primary part it is
the unramified Artin formula together with valuation zero.  The finite
cyclotomic character then detects that the full local Artin symbol is
trivial.
-/

@[expose] public section

open scoped NNReal NumberField ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open LubinTate

attribute [local instance] rationalCyclotomicPrimeFact

attribute [local instance]
  KummerTheory.rationalCyclotomicLevelFiniteDimensional
  KummerTheory.rationalCyclotomicLevelIsAbelianGalois

section FinitePlaceLocalCalculation

attribute [local instance]
  rationalFinitePlaceBaseNontriviallyNormedField
  rationalFinitePlaceBaseLocallyCompactSpace
  rationalFinitePlaceBaseIsUltrametricDist
  rationalFinitePlaceBaseValued
  rationalFinitePlaceBaseValuativeRel
  rationalFinitePlaceBaseValuationIsNontrivial
  rationalFinitePlaceBaseValuationCompatible
  rationalFinitePlaceBaseValuativeRelIsNontrivial
  rationalFinitePlaceBaseIsValuativeTopology
  rationalFinitePlaceBaseIsNonarchimedeanLocalField

private theorem
    rationalRayNorm_integerUnitsMap_mem_higherPrincipalUnits_iff
    (q : Nat.Primes) (n : ℕ)
    (u : 𝒪[RationalCyclotomicPrincipalPrimeCompletion q]ˣ) :
    Units.mapEquiv
          (((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
            (padicIntEquivValuationSubring q.val)).toMulEquiv) u ∈
        higherPrincipalUnitGroup
          (padicLocalField q.val).toCompleteDVF n ↔
      u ∈ principalUnits
        (RationalCyclotomicPrincipalPrimeCompletion q) n := by
  let F := RationalCyclotomicPrincipalPrimeCompletion q
  let eO :
      𝒪[F] ≃+* (padicLocalField q.val).valuationSubring :=
    (rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
      (padicIntEquivValuationSubring q.val)
  change
    eO (u : 𝒪[F]) - 1 ∈
        (padicLocalField q.val).toCompleteDVF.maximalIdeal ^ n ↔
      (u : 𝒪[F]) - 1 ∈
        (IsLocalRing.maximalIdeal 𝒪[F]) ^ n
  simpa only [map_sub, map_one] using
    (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      eO n ((u : 𝒪[F]) - 1))

private theorem rationalRayNorm_fieldUnitsMap_integerUnits
    (q : Nat.Primes)
    (u : 𝒪[RationalCyclotomicPrincipalPrimeCompletion q]ˣ) :
    Units.map
        (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
        (IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          (RationalCyclotomicPrincipalPrimeCompletion q) u) =
      CompleteDVF.valuationSubringUnitsToFieldUnits
        (padicLocalField q.val).toCompleteDVF
        (Units.mapEquiv
          (((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
            (padicIntEquivValuationSubring q.val)).toMulEquiv) u) := by
  let F := RationalCyclotomicPrincipalPrimeCompletion q
  let eK := rationalFinitePlaceCompletionRingEquivPadic q
  let eO :
      𝒪[F] ≃+* (padicLocalField q.val).valuationSubring :=
    (rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
      (padicIntEquivValuationSubring q.val)
  apply Units.ext
  change
    eK (algebraMap 𝒪[F] F
        ((u : 𝒪[F]ˣ) : 𝒪[F])) =
      algebraMap (padicLocalField q.val).valuationSubring ℚ_[q.val]
        (eO ((u : 𝒪[F]ˣ) : 𝒪[F]))
  calc
    eK (algebraMap 𝒪[F] F
        ((u : 𝒪[F]ˣ) : 𝒪[F])) =
      algebraMap ℤ_[q.val] ℚ_[q.val]
        ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
          ((u : 𝒪[F]ˣ) : 𝒪[F])) :=
      rationalFinitePlaceCompletionIntegerRingEquivPadicInt_coe
        q ((u : 𝒪[F]ˣ) : 𝒪[F])
    _ =
      algebraMap (padicLocalField q.val).valuationSubring ℚ_[q.val]
        (padicIntEquivValuationSubring q.val
          ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
            ((u : 𝒪[F]ˣ) : 𝒪[F]))) := by
        change
          (((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
              ((u : 𝒪[F]ˣ) : 𝒪[F]) : ℤ_[q.val]) : ℚ_[q.val]) =
            ((padicIntEquivValuationSubring q.val
              ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
                ((u : 𝒪[F]ˣ) : 𝒪[F])) :
                (padicDVRValuation q.val).valuationSubring) : ℚ_[q.val])
        exact
          (padicIntEquivValuationSubring_coe q.val
            ((rationalFinitePlaceCompletionIntegerRingEquivPadicInt q)
              ((u : 𝒪[F]ˣ) : 𝒪[F]))).symm
    _ =
      algebraMap (padicLocalField q.val).valuationSubring ℚ_[q.val]
        (eO ((u : 𝒪[F]ˣ) : 𝒪[F])) :=
      rfl

/-- The canonical rational-completion equivalence transports the
topology-first principal-unit subgroup to the packaged higher-principal-unit
subgroup in the standard `q`-adic field. -/
theorem
    rationalFinitePlaceFieldPrincipalUnits_map_eq_padicHigherPrincipalUnits
    (q : Nat.Primes) (n : ℕ) :
    let vQ :=
      HeightOneSpectrum.adicAbv ℚ
        (RayClass.rationalPrime q)
    let eK :=
      rationalFinitePlaceCompletionRingEquivPadic q
    (fieldPrincipalUnits vQ.Completion n).map
        (Units.map eK.toMonoidHom) =
      (higherPrincipalUnitGroup
        (padicLocalField q.val).toCompleteDVF n).map
        (CompleteDVF.valuationSubringUnitsToFieldUnits
          (padicLocalField q.val).toCompleteDVF) := by
  intro vQ
  let eO :
      𝒪[vQ.Completion] ≃+*
        (padicLocalField q.val).valuationSubring :=
    (rationalFinitePlaceCompletionIntegerRingEquivPadicInt q).trans
      (padicIntEquivValuationSubring q.val)
  let eU :
      𝒪[vQ.Completion]ˣ ≃*
        (padicLocalField q.val).valuationSubringˣ :=
    Units.mapEquiv eO.toMulEquiv
  let jQ : 𝒪[vQ.Completion]ˣ →* vQ.Completionˣ :=
    IsNonarchimedeanLocalField.integerUnitsToFieldUnits vQ.Completion
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change
      z ∈
        (principalUnits vQ.Completion n).map jQ at hz
    obtain ⟨u, hu, rfl⟩ := hz
    refine
      ⟨eU u,
        (rationalRayNorm_integerUnitsMap_mem_higherPrincipalUnits_iff
          q n u).2 hu,
        ?_⟩
    exact (rationalRayNorm_fieldUnitsMap_integerUnits q u).symm
  · rintro ⟨u, hu, rfl⟩
    let z : 𝒪[vQ.Completion]ˣ := eU.symm u
    have hzu :
        eU z = u :=
      eU.apply_symm_apply u
    refine
      ⟨jQ z, ⟨z, ?_, rfl⟩, ?_⟩
    · apply
      (rationalRayNorm_integerUnitsMap_mem_higherPrincipalUnits_iff
          q n z).1
      exact hzu.symm ▸ hu
    · exact
        (rationalRayNorm_fieldUnitsMap_integerUnits q z).trans
          (congrArg
            (CompleteDVF.valuationSubringUnitsToFieldUnits
              (padicLocalField q.val).toCompleteDVF)
            hzu)

section PrimePowerCalculation

attribute [local instance]
  rationalCyclotomicPrincipalPrimePadicLevelFiniteDimensional

noncomputable local instance
    rationalCyclotomicRayNormPadicLevelIsAbelianGalois
    (q : Nat.Primes) (n : ℕ) :
    IsAbelianGalois ℚ_[q.val]
      (RationalCyclotomicPrincipalPrimePadicLevel q n) :=
  standardLubinTateLevelField_isAbelianGalois
    (padicLocalField q.val)
    (padicMultiplicativeLubinTateSeries_isUniformizer q.val) n

/-- A rational higher unit has trivial local Artin image in the standard
multiplicative Lubin--Tate level.  This is the purely `q`-adic part of the
prime-power argument; the semilinear transport to the localized global
cyclotomic field is handled separately below. -/
private theorem rationalPrimePowerPadicAbelianLocalArtin_eq_one
    (q : Nat.Primes) (n : ℕ)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    abelianLocalArtinMonoidHom ℚ_[q.val]
        (RationalCyclotomicPrincipalPrimePadicLevel q n)
        (Units.map
          (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm x)) = 1 := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime q
  let vQ := HeightOneSpectrum.adicAbv ℚ v
  let eK := rationalFinitePlaceCompletionRingEquivPadic q
  let eC :
      vQ.Completionˣ ≃ₜ* (v.adicCompletion ℚ)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let localInput : vQ.Completionˣ := eC.symm x
  let T := RationalCyclotomicPrincipalPrimePadicLevel q n
  have hxMap :
      x ∈
        (fieldPrincipalUnits vQ.Completion (n + 1)).map
          eC.toMonoidHom := by
    rw [
      GlobalClassFields.finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup
          (K := ℚ) v (n + 1)]
    exact hx
  have hlocalInput :
      localInput ∈
        fieldPrincipalUnits vQ.Completion (n + 1) := by
    obtain ⟨y, hy, hyx⟩ := hxMap
    have hylocal : y = localInput := by
      have hyx' : eC y = x := hyx
      apply eC.injective
      exact hyx'.trans (eC.apply_symm_apply x).symm
    rw [← hylocal]
    exact hy
  have hxMapped :
      Units.map eK.toMonoidHom localInput ∈
        (higherPrincipalUnitGroup
          (padicLocalField q.val).toCompleteDVF (n + 1)).map
          (CompleteDVF.valuationSubringUnitsToFieldUnits
            (padicLocalField q.val).toCompleteDVF) := by
    rw [←
      rationalFinitePlaceFieldPrincipalUnits_map_eq_padicHigherPrincipalUnits
        q (n + 1)]
    exact ⟨localInput, hlocalInput, rfl⟩
  obtain ⟨u, hu, hux⟩ := hxMapped
  have hPadic :
      abelianLocalArtinMonoidHom ℚ_[q.val] T
          (Units.map eK.toMonoidHom localInput) = 1 := by
    rw [← hux]
    simpa only [standardLubinTateUnitFactorFieldUnit] using
      (padicMultiplicativeAbelianLocalArtin_eq_one_of_mem_higherPrincipalUnitGroup
        q.val n u hu)
  simpa only [T, eK, localInput, eC, vQ, v] using hPadic

private theorem rationalCyclotomicChosenFinitePlaceArtin_apply
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) (x : (v.adicCompletion ℚ)ˣ) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ) (L := KummerTheory.rationalCyclotomicLevel m) v x =
      finitePlaceArtinMonoidHomOfExtension
        (K := ℚ) (L := KummerTheory.rationalCyclotomicLevel m) v
        (rationalCyclotomicChosenFinitePlaceExtension m v) x :=
  rfl

/-- The standard `q`-adic calculation evaluated on the canonical input used
by the finite-place Artin construction. -/
private theorem rationalPrimePowerFinitePlaceLocalInputPadicArtin_eq_one
    (q : Nat.Primes) (n : ℕ)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    abelianLocalArtinMonoidHom ℚ_[q.val]
        (RationalCyclotomicPrincipalPrimePadicLevel q n)
        (Units.map
          (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
          (finitePlaceLocalArtinInput
            (RayClass.rationalPrime q) x)) = 1 := by
  change
    abelianLocalArtinMonoidHom ℚ_[q.val]
        (RationalCyclotomicPrincipalPrimePadicLevel q n)
        (Units.map
          (rationalFinitePlaceCompletionRingEquivPadic q).toMonoidHom
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm x)) = 1
  exact rationalPrimePowerPadicAbelianLocalArtin_eq_one q n x hx

/-- The normalized local calculation, transported through the decomposition
group inclusion.  This bridge contains no semilinear instance search. -/
private theorem rationalPrimePowerFinitePlaceArtinOfExtension_eq_one
    (q : Nat.Primes) (n : ℕ)
    (x :
      ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    finitePlaceArtinMonoidHomOfExtension
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel
          (rationalCyclotomicPrincipalPrimeModulus q n))
        (RayClass.rationalPrime q)
        (rationalCyclotomicChosenFinitePlaceExtension
          (rationalCyclotomicPrincipalPrimeModulus q n)
          (RayClass.rationalPrime q)) x = 1 := by
  exact
    rationalCyclotomicPrincipalPrime_finitePlaceArtinOfExtension_eq_one_of_padic
      q n x
      (rationalPrimePowerFinitePlaceLocalInputPadicArtin_eq_one q n x hx)

/-- A principal unit of depth `n + 1` has trivial chosen finite-place
Artin symbol in the genuine `q ^ (n + 1)`-st rational cyclotomic level. -/
theorem
    rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup
    (q : Nat.Primes) (n : ℕ)
    (x :
      ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q) (n + 1)) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L :=
          KummerTheory.rationalCyclotomicLevel
            (rationalCyclotomicPrincipalPrimeModulus q n))
        (RayClass.rationalPrime q) x =
      1 := by
  have h := rationalCyclotomicChosenFinitePlaceArtin_apply
    (rationalCyclotomicPrincipalPrimeModulus q n) (RayClass.rationalPrime q) x
  with_reducible exact h.trans (rationalPrimePowerFinitePlaceArtinOfExtension_eq_one q n x hx)

/-- The positive-depth form of the prime-power calculation.  Eliminating
the successor before introducing a cyclotomic level avoids transporting its
dependent field and instance data later in the full-level coordinate proof. -/
private theorem
    rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup_pos
    (q : Nat.Primes) (k : ℕ) (hk : k ≠ 0)
    (mp : ℕ+) (hmp : (mp : ℕ) = q.val ^ k)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q) k) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel mp)
        (RayClass.rationalPrime q) x = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hlevel :
      mp = rationalCyclotomicPrincipalPrimeModulus q n := by
    apply Subtype.ext
    exact hmp
  subst mp
  exact
    rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup
      q n x hx

/-- A valuation-zero input away from a named cyclotomic level has trivial
chosen Artin value.  Keeping the level as a positive-natural variable makes
the instance owner identical on both sides of the imported calculation. -/
private theorem rationalCyclotomicRayNormAwayChosenFinitePlaceArtin_eq_one
    (mp : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.val ∣ (mp : ℕ))
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hzero : rationalCyclotomicArtinLocalExponent q x = 0) :
    chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel mp)
        (RayClass.rationalPrime q) x = 1 := by
  exact
    chosenFinitePlaceArtinMonoidHom_eq_one_of_not_dvd_of_localExponent_eq_zero
      mp q hq x hzero

end PrimePowerCalculation

/-- Membership in a rational local higher-unit group forces the normalized
cyclotomic Artin exponent to vanish.  This boundary keeps the completion and
valuation expansion out of the full cyclotomic-coordinate calculation. -/
private theorem
    rationalCyclotomicRayNormLocalExponent_eq_zero_of_mem_localHigherUnitGroup
    (q : Nat.Primes) (n : ℕ)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q) n) :
    rationalCyclotomicArtinLocalExponent q x = 0 := by
  change
    IsNonarchimedeanLocalField.valuationMap
        (HeightOneSpectrum.adicAbv ℚ
          (RayClass.rationalPrime q)).Completion
        (Additive.ofMul
          ((finitePlaceCompletionUnitsContinuousMulEquiv
            (RayClass.rationalPrime q)).symm x)) =
      0
  exact
    (open _root_.GlobalClassFieldTheory.GlobalClassFields in
      finitePlaceCompletion_valuationMap_eq_zero_of_mem_localHigherUnitGroup
        (K := ℚ) (RayClass.rationalPrime q) n x hx)

private theorem rationalCyclotomicRayNorm_primePowerArtin_eq_one
    (m : ℕ+) (p q : Nat.Primes) (hk : (m : ℕ).factorization p.val ≠ 0)
    (mp : ℕ+) (hmp : (mp : ℕ) = p.val ^ (m : ℕ).factorization p.val)
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx : x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
      (RayClass.rationalPrime q) ((m : ℕ).factorization q.val)) :
    chosenFinitePlaceArtinMonoidHom
      (K := ℚ) (L := KummerTheory.rationalCyclotomicLevel mp)
      (RayClass.rationalPrime q) x = 1 := by
  let k := (m : ℕ).factorization p.val
  have hAwayDvd (hpq : p ≠ q) : ¬ q.val ∣ (mp : ℕ) := by
    rw [hmp]
    have hqNotDvdP : ¬ q.val ∣ p.val := by
      intro hqp
      rcases (Nat.dvd_prime p.property).1 hqp with hqOne | hqpEq
      · exact q.property.ne_one hqOne
      · exact hpq (Subtype.ext hqpEq.symm)
    have hqCoprimeP : Nat.Coprime q.val p.val :=
      q.property.coprime_iff_not_dvd.mpr hqNotDvdP
    exact q.property.coprime_iff_not_dvd.mp (hqCoprimeP.pow_right k)
  by_cases hpq : p = q
  · subst q
    exact rationalPrimePowerChosenFinitePlaceArtin_eq_one_of_mem_localHigherUnitGroup_pos
      p k hk mp hmp x hx
  · have hzero := rationalCyclotomicRayNormLocalExponent_eq_zero_of_mem_localHigherUnitGroup
      q ((m : ℕ).factorization q.val) x hx
    exact rationalCyclotomicRayNormAwayChosenFinitePlaceArtin_eq_one mp q (hAwayDvd hpq) x hzero

private theorem rationalCyclotomicRayNorm_levelCoordinate_eq_one
    (m mp : ℕ+) (d : ℕ) (hmp : (mp : ℕ) = d)
    (q : Nat.Primes) (hpow : d ∣ (m : ℕ))
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hArtin : chosenFinitePlaceArtinMonoidHom
      (K := ℚ) (L := KummerTheory.rationalCyclotomicLevel mp)
      (RayClass.rationalPrime q) x = 1) :
    let L := KummerTheory.rationalCyclotomicLevel m
    let σ := chosenFinitePlaceArtinMonoidHom (K := ℚ) (L := L) (RayClass.rationalPrime q) x
    ZMod.unitsMap hpow (IsCyclotomicExtension.Rat.galEquivZMod (m : ℕ) L σ) = 1 := by
  subst d
  intro L σ
  let P := KummerTheory.rationalCyclotomicLevel mp
  let : NumberField P := KummerTheory.rationalCyclotomicLevel_numberField mp
  let : IsCyclotomicExtension {(mp : ℕ)} ℚ P :=
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension mp
  let : FiniteDimensional ℚ P := KummerTheory.rationalCyclotomicLevelFiniteDimensional mp
  let : IsAbelianGalois ℚ P := KummerTheory.rationalCyclotomicLevelIsAbelianGalois mp
  have hPL : P ≤ L := KummerTheory.rationalCyclotomicLevel_mono (m := mp) (n := m) hpow
  let inclusion := IntermediateField.inclusion hPL
  let algPL : Algebra P L := inclusion.toRingHom.toAlgebra
  let : SMul P L := algPL.toSMul
  let : IsScalarTower ℚ P L := IsScalarTower.of_algHom inclusion
  have hrestrict := chosenFinitePlaceArtinMonoidHom_restrict_tower
    (K := ℚ) (L := L) (E := KummerTheory.rationalCyclotomicLevel mp) (RayClass.rationalPrime q)
  have hprojection := IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply
    (m : ℕ) L (KummerTheory.rationalCyclotomicLevel mp) hpow σ
  rw [← hprojection]
  change IsCyclotomicExtension.Rat.galEquivZMod (mp : ℕ)
    (KummerTheory.rationalCyclotomicLevel mp)
    (((AlgEquiv.restrictNormalHom (KummerTheory.rationalCyclotomicLevel mp)).comp
      (chosenFinitePlaceArtinMonoidHom (K := ℚ) (L := L) (RayClass.rationalPrime q))) x) = 1
  rw [hrestrict, hArtin, map_one]


private theorem rationalCyclotomicRayNorm_primePowerCoordinate
    (m : ℕ+) (p q : Nat.Primes) (hp : p.val ∣ (m : ℕ))
    (hpow : p.val ^ (m : ℕ).factorization p.val ∣ (m : ℕ))
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ)
    (hx : x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
      (RayClass.rationalPrime q) ((m : ℕ).factorization q.val)) :
    let L := KummerTheory.rationalCyclotomicLevel m
    let σ := chosenFinitePlaceArtinMonoidHom (K := ℚ) (L := L) (RayClass.rationalPrime q) x
    ZMod.unitsMap hpow (IsCyclotomicExtension.Rat.galEquivZMod (m : ℕ) L σ) = 1 := by
  let k := (m : ℕ).factorization p.val
  let mp : ℕ+ := ⟨p.val ^ k, pow_pos p.property.pos k⟩
  have hk : k ≠ 0 := (p.property.factorization_pos_of_dvd m.ne_zero hp).ne'
  have hmp : (mp : ℕ) = p.val ^ k := rfl
  have h := rationalCyclotomicRayNorm_primePowerArtin_eq_one m p q hk mp hmp x hx
  exact rationalCyclotomicRayNorm_levelCoordinate_eq_one m mp _ hmp q hpow x h

/-- The rational ray-class higher-unit group at `q` consists of actual
local norms from the chosen completion of the genuine cyclotomic level. -/
theorem
    rationalCyclotomicLevel_localHigherUnitGroup_le_chosenLocalNorm
    (m : ℕ+) (q : Nat.Primes) :
    ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q)
        (RayClass.rationalFiniteModulus (m : ℕ)
          (RayClass.rationalPrime q)) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m)
        (RayClass.rationalPrime q) := by
  intro x hxMod
  rw [← chosenFinitePlaceArtinMonoidHom_ker,
    MonoidHom.mem_ker]
  have hx :
      x ∈ ClassFieldTheory.rayLocalHigherUnitGroup
        (RayClass.rationalPrime q)
        ((m : ℕ).factorization q.val) := by
    simpa only [RayClass.rationalFiniteModulus_apply,
      RayClass.natGenerator_rationalPrime] using hxMod
  let L := KummerTheory.rationalCyclotomicLevel m
  let : IsCyclotomicExtension {(m : ℕ)} ℚ L := by
    simpa only [L] using
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension m
  let : FiniteDimensional ℚ L :=
    KummerTheory.rationalCyclotomicLevelFiniteDimensional m
  let : IsAbelianGalois ℚ L :=
    KummerTheory.rationalCyclotomicLevelIsAbelianGalois m
  let σ : Gal(L / ℚ) :=
    chosenFinitePlaceArtinMonoidHom
      (K := ℚ) (L := L) (RayClass.rationalPrime q) x
  apply
    (IsCyclotomicExtension.Rat.galEquivZMod
      (m : ℕ) L).injective
  apply Units.ext
  let e :=
    ZMod.equivPi (n := (m : ℕ)) m.property.ne'
  apply e.injective
  funext r
  have hrPrime : r.val.Prime :=
    Nat.prime_of_mem_primeFactors r.property
  let p : Nat.Primes := ⟨r.val, hrPrime⟩
  let k := (m : ℕ).factorization p.val
  have hpDvd :
      p.val ∣ (m : ℕ) :=
    Nat.dvd_of_mem_primeFactors r.property
  have hpow : p.val ^ k ∣ (m : ℕ) :=
    (p.property.pow_dvd_iff_le_factorization m.property.ne').2 le_rfl
  have hcoordinate := rationalCyclotomicRayNorm_primePowerCoordinate m p q hpDvd hpow x hx
  have heval (z : ZMod (m : ℕ)) :
      e z r =
        ZMod.castHom hpow (ZMod (p.val ^ k)) z := by
    change
      ((Pi.evalRingHom
          (fun s : (m : ℕ).primeFactors =>
            ZMod (s.val ^ (m : ℕ).factorization s.val)) r).comp
        e.toRingHom) z =
          ZMod.castHom hpow (ZMod (p.val ^ k)) z
    exact RingHom.congr_fun (Subsingleton.elim _ _) z
  rw [map_one, heval, heval]
  simpa only [p, k, ZMod.unitsMap_val,
    ZMod.castHom_apply, map_one, Units.val_one] using
    congrArg
      (fun u : (ZMod (p.val ^ k))ˣ =>
        (u : ZMod (p.val ^ k)))
      hcoordinate

end FinitePlaceLocalCalculation

/-- At every finite rational place, the local higher-unit group prescribed
by `(m)` lies in the chosen local norm subgroup of `ℚ(μ_m)`. -/
theorem rationalCyclotomicLevel_rationalModulus_localNorm
    (m : ℕ+)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ClassFieldTheory.rayLocalHigherUnitGroup v
        (RayClass.rationalFiniteModulus (m : ℕ) v) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m) v := by
  let q : Nat.Primes :=
    Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v
  have hv :
      RayClass.rationalPrime q = v := by
    change
      (Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)) v) =
        v
    exact
      (Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm_apply_apply v
  rw [← hv]
  exact
    rationalCyclotomicLevel_localHigherUnitGroup_le_chosenLocalNorm m q

/-- The rational ray congruence subgroup modulo `(m)` is contained in the
genuine idèle-class norm range from the actual cyclotomic level `ℚ(μ_m)`. -/
theorem
    rationalCongruenceSubgroup_le_rationalCyclotomicLevelIdeleClassNormRange
    (m : ℕ) (hm : m ≠ 0) :
    let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
    RayClass.Modulus.congruenceSubgroup
        (RayClass.rationalModulus m) ≤
      (_root_.ideleClassNorm ℚ
        (KummerTheory.rationalCyclotomicLevel mp)).range := by
  intro mp
  let L := KummerTheory.rationalCyclotomicLevel mp
  have hlocal :
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        ClassFieldTheory.rayLocalHigherUnitGroup v
            (RayClass.rationalFiniteModulus m v) ≤
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := ℚ) (L := L) v := by
    intro v
    have h := rationalCyclotomicLevel_rationalModulus_localNorm mp v
    have hmp : (mp : ℕ) = m := rfl
    rw [hmp] at h
    with_reducible exact h
  have hfinite :
      GlobalClassFields.ideleClassNormDefiningModulus
          (K := ℚ) (L := L) ≤
        RayClass.rationalFiniteModulus m :=
    GlobalClassFields.ideleClassNormDefiningModulus_le_of_localHigherUnitGroup_le
        (K := ℚ) (L := L)
        (RayClass.rationalFiniteModulus m) hlocal
  have hmodulus :
      RayClass.Modulus.narrowOfFinite
          (GlobalClassFields.ideleClassNormDefiningModulus
            (K := ℚ) (L := L)) ≤
        RayClass.rationalModulus m := by
    classical
    refine ⟨hfinite, ?_⟩
    change
      (Finset.univ : Finset (RayClass.RealPlace ℚ)) ⊆
        Finset.univ
    exact fun _ h => h
  exact
    (GlobalClassFields.rayClassCongruenceSubgroup_antitone
      (K := ℚ) hmodulus).trans
      (GlobalClassFields.ideleClassNormDefiningModulus_isDefiningModulus
          (K := ℚ) (L := L))

/-- The genuine idèle-class norm range from the actual finite cyclotomic
level is exactly the rational ray congruence subgroup modulo `(m)`. -/
theorem
    rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
    (m : ℕ) (hm : m ≠ 0) :
    let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
    (_root_.ideleClassNorm ℚ
      (KummerTheory.rationalCyclotomicLevel mp)).range =
      RayClass.Modulus.congruenceSubgroup
        (RayClass.rationalModulus m) := by
  dsimp only
  let : NeZero m := ⟨hm⟩
  let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
  let L := KummerTheory.rationalCyclotomicLevel mp
  let : IsCyclotomicExtension {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, Nat.pos_of_ne_zero hm⟩) :=
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      ⟨m, Nat.pos_of_ne_zero hm⟩
  let H :=
    RayClass.Modulus.congruenceSubgroup
      (RayClass.rationalModulus m)
  let N :=
    (_root_.ideleClassNorm ℚ L).range
  have hHN : H ≤ N := by
    simpa only [H, N, L, mp] using
      rationalCongruenceSubgroup_le_rationalCyclotomicLevelIdeleClassNormRange
        m hm
  have hindex : H.index = N.index := by
    calc
      H.index =
          Nat.card
            (IdeleClassGroup ℚ ⧸
              RayClass.Modulus.congruenceSubgroup
                (RayClass.rationalModulus m)) := by
        rw [Subgroup.index_eq_card]
      _ = m.totient :=
        KroneckerWeber.rationalRayClassFieldQuotient_card_eq_totient m hm
      _ = Module.finrank ℚ L := by
        simpa only [L, mp] using
          (IsCyclotomicExtension.Rat.finrank m L).symm
      _ = N.index := by
        simpa only [N] using
          (ideleClassNorm_index_eq_finrank_abelian ℚ L).symm
  apply le_antisymm
  · by_contra hNH
    have hne : H ≠ N := by
      intro hEq
      exact hNH hEq.symm.le
    have hstrict : H < N :=
      lt_of_le_of_ne hHN hne
    have hindexStrict :=
      Subgroup.index_strictAnti hstrict
    rw [hindex] at hindexStrict
    exact (Nat.lt_irrefl _ hindexStrict)
  · exact hHN

/-- The standard cyclotomic field `CyclotomicField m ℚ` has the same
actual idèle-class norm range, namely the rational ray congruence subgroup
modulo `(m)`. -/
theorem
    rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup
    (m : ℕ) (hm : m ≠ 0) :
    (_root_.ideleClassNorm ℚ
      (CyclotomicField m ℚ)).range =
      RayClass.Modulus.congruenceSubgroup
        (RayClass.rationalModulus m) := by
  let mp : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
  let L := KummerTheory.rationalCyclotomicLevel mp
  let C := CyclotomicField m ℚ
  let : NeZero m := ⟨hm⟩
  let : IsCyclotomicExtension {m} ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨m, Nat.pos_of_ne_zero hm⟩) :=
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      ⟨m, Nat.pos_of_ne_zero hm⟩
  let : IsCyclotomicExtension {m} ℚ C :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let e : L ≃ₐ[ℚ] C :=
    IsCyclotomicExtension.algEquiv {m} ℚ L C
  calc
    (_root_.ideleClassNorm ℚ C).range =
        (_root_.ideleClassNorm ℚ L).range := by
      simpa only [ordinaryIdeleClassNorm_range_eq_relative] using
        (ideleClassNorm_range_algEquiv
          (K := ℚ) e)
    _ =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.rationalModulus m) := by
      simpa only [L, mp] using
        rationalCyclotomicLevel_ideleClassNorm_range_eq_rationalCongruenceSubgroup
          m hm

end Reciprocity
end GlobalClassFieldTheory
