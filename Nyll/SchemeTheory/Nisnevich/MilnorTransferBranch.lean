/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferDegree
public import Nyll.SchemeTheory.RingTheory.Localization.InertiaDegree
public import StacksFrontier.RingTheory.Nagata.JapaneseCriteria

/-! # A branch of local degree prime to a given prime -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing Module

variable (R F H : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Field H] [Algebra R F] [IsFractionRing R F]
    [Algebra F H] [FiniteDimensional F H] [Algebra R H] [IsScalarTower R F H]

include F in
theorem integralClosure_dedekind [h : IsJapaneseRing R] :
    IsDedekindDomain (integralClosure R H) := by
  have := module_finite_integralClosure_of_isJapaneseRing h F H
  exact { IsNoetherianRing.of_finite R (integralClosure R H),
    Ring.DimensionLEOne.of_isIntegral R (integralClosure R H),
    integralClosure.isIntegrallyClosedOfFiniteExtension F with }

omit [FiniteDimensional F H] in
private theorem exists_coprime_weight
    (A : Type u) [CommRing A] [IsDedekindDomain A] [Algebra R A] [Module.Finite R A]
    [Algebra A H] [IsScalarTower R A H] [IsFractionRing A H]
    {p : ℕ} (hp : p.Prime) (hd : p.Coprime (finrank F H)) :
    ∃ q : (maximalIdeal R).primesOver A,
      p.Coprime (q.val.ramificationIdx R * q.val.inertiaDeg R) := by
  classical
  have := FaithfulSMul.of_field_isFractionRing R A F H
  by_contra! hn
  apply (hp.coprime_iff_not_dvd.mp hd)
  rw [IsFractionRing.finrank_eq R F A H,
    ← Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal R) A]
  exact Finset.dvd_sum fun q _ => not_not.mp (mt hp.coprime_iff_not_dvd.mpr (hn q))

private theorem finite_of_rank {k l : Type u} [Field k] [Field l] [Algebra k l]
    (h : 0 < finrank k l) : FiniteDimensional k l :=
  Module.finite_of_finrank_pos h

/-- Over a discrete valuation ring with finite normalization, an extension of
degree prime to `p` has a branch of local degree prime to `p`. -/
theorem exists_coprime_dvr [h : IsJapaneseRing R]
    {p : ℕ} (hp : p.Prime) (hd : p.Coprime (finrank F H)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T)
      (_ : Algebra R T) (_ : IsLocalHom (algebraMap R T)) (_ : Algebra T H)
      (_ : IsFractionRing T H) (_ : IsScalarTower R T H) (_ : IsJapaneseRing T)
      (_ : FiniteDimensional (ResidueField R) (ResidueField T)),
      p.Coprime ((maximalIdeal T).ramificationIdx R *
        finrank (ResidueField R) (ResidueField T)) := by
  let A := ↥(integralClosure R H)
  have : Module.Finite R A := module_finite_integralClosure_of_isJapaneseRing h F H
  have : IsDedekindDomain A := integralClosure_dedekind R F H
  have : IsFractionRing A H := integralClosure.isFractionRing_of_finite_extension F H
  have := FaithfulSMul.of_field_isFractionRing R A F H
  obtain ⟨q, hq⟩ := exists_coprime_weight R F H A hp hd
  have h0 := Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.not_a_field R) q.property
  have hq' : q.val.IsMaximal := q.property.1.isMaximal h0
  have : q.val.LiesOver (maximalIdeal R) := q.property.2
  let T := Localization.AtPrime q.val
  let : Algebra T H := IsLocalization.localizationAlgebraOfSubmonoidLe T H
    q.val.primeCompl (nonZeroDivisors A) q.val.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A T H := IsLocalization.localization_isScalarTower_of_submonoid_le T H
    q.val.primeCompl (nonZeroDivisors A) q.val.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A h0 T
  have : IsLocalHom (algebraMap R T) := by
    constructor
    intro x hu
    apply notMem_maximalIdeal.mp
    intro hx
    apply notMem_maximalIdeal.mpr hu
    rw [IsScalarTower.algebraMap_apply R A T,
      IsLocalization.AtPrime.to_map_mem_maximal_iff T q.val]
    exact (q.val.mem_of_liesOver (maximalIdeal R) x).mp hx
  have hloc := IsLocalization.AtPrime.ramificationIdx_mul_inertiaDeg_maximalIdeal R q.val
    (IsDiscreteValuationRing.not_a_field T)
  rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R)] at hloc
  change (maximalIdeal T).ramificationIdx R * finrank (ResidueField R) (ResidueField T) =
    _ at hloc
  rw [← hloc] at hq
  have hpos : 0 < finrank (ResidueField R) (ResidueField T) := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hp.coprime_iff_not_dvd.mp hq (by rw [hz, mul_zero]; exact dvd_zero p)
  have hfin := finite_of_rank hpos
  have := Module.Finite.finiteType (R := R) A
  have hA : IsJapaneseRing A := isJapaneseRing_of_quasiFinite h
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.val.primeCompl T H,
    IsScalarTower.to₁₃₄ R A T H,
    (isN1_and_isJapaneseRing_of_isLocalization q.val.primeCompl T).2 hA, hfin, hq⟩

end AlgebraicGeometry.RingMilnor.BassTate
