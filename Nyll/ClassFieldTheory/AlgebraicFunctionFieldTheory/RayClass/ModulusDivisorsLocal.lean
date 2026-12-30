/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HigherUnitBaseChange
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusMultiplicativeJets

/-! # Rational functions satisfying one local modulus condition

At depth zero we divide by integral units. Positive depths retain the
unit class modulo the specified power of the maximal ideal. The condition
is unchanged on passing from a local ring to its completion.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve
open scoped WithZero

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The subgroup of rational functions which are units congruent to one
to order `m v` at `v`. -/
def congruenceAt (m : Modulus k K) (v : Place k K) : Subgroup Kˣ :=
  (localHigherUnitGroup v (m v)).comap (Units.map (algebraMap K v.adicCompletion))

theorem congruenceAt_antitone {m n : Modulus k K} (h : n ≤ m) (v : Place k K) :
    congruenceAt m v ≤ congruenceAt n v :=
  Subgroup.comap_mono (localHigherUnitGroup_antitone v (h v))

variable (m : Modulus k K) (v : Place k K) (x : Kˣ)

/-- The local quotient uses exactly the congruence subgroup on the
valuation ring of the original field, including at depth zero. -/
theorem mem_congruenceAt_iff :
    x ∈ congruenceAt m v ↔ v.CongruentOne (m v) (x : K) := by
  change Units.map (algebraMap K v.adicCompletion) x ∈ localHigherUnitGroup v (m v) ↔ _
  by_cases hn : m v = 0
  · rw [hn, localHigherUnitGroup_zero, v.congruentOne_zero_iff]
    refine (RestrictedProduct.DiscreteValuation.mem_localUnits_iff v.adicCompletion
      (Units.map (algebraMap K v.adicCompletion) x)).trans ?_
    change Valued.v (algebraMap K v.adicCompletion (x : K)) = 1 ↔ _
    rw [valued_algebraMap_adicCompletion]
    constructor
    · intro hx
      let a : v.toValuationSubring := ⟨x, v.mem_iff_adicValuation_le_one.mpr hx.le⟩
      have hu := (v.adicValuation_coe_eq_one_iff a).mp hx
      exact ⟨hu.unit, rfl⟩
    · rintro ⟨u, hu⟩
      rw [← hu]
      exact (v.adicValuation_coe_eq_one_iff u.val).mpr u.isUnit
  · rw [localHigherUnitGroup_iff_valuation_sub_one_le v _ (Nat.pos_of_ne_zero hn),
      v.congruentOne_iff_adicValuation_sub_one_le hn]
    change Valued.v (algebraMap K v.adicCompletion (x : K) - 1) ≤ _ ↔ _
    rw [← map_one (algebraMap K v.adicCompletion), ← map_sub,
      valued_algebraMap_adicCompletion, Place.adicValuation]

/-- The valuation formulation makes both the unit and the congruence
condition explicit, with the same formula at all depths. -/
theorem mem_congruenceAt_valuation_iff :
    x ∈ congruenceAt m v ↔ v.adicValuation (x : K) = 1 ∧
      v.adicValuation ((x : K) - 1) ≤ WithZero.exp (-(m v : ℤ)) := by
  rw [mem_congruenceAt_iff]
  constructor
  · intro hx
    obtain ⟨u, hu, h⟩ := hx
    rw [← hu]
    refine ⟨(v.adicValuation_coe_eq_one_iff u.val).mpr u.isUnit, ?_⟩
    rw [← v.heightOneSpectrum_asIdeal,
      ← v.heightOneSpectrum.intValuation_le_pow_iff_mem, ← v.adicValuation_coe] at h
    exact h
  · rintro ⟨hu, h⟩
    by_cases hn : m v = 0
    · rw [hn, v.congruentOne_zero_iff]
      let a : v.toValuationSubring := ⟨x, v.mem_iff_adicValuation_le_one.mpr hu.le⟩
      exact ⟨((v.adicValuation_coe_eq_one_iff a).mp hu).unit, rfl⟩
    · exact (v.congruentOne_iff_adicValuation_sub_one_le hn _).mpr h

end FunctionField.RayClass
