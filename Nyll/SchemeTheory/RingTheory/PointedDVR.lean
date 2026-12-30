/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.PointedDVRUnits

/-! # Invariance of the local divisor term under pointed unramified extensions

Let two discrete valuation rings be related by a local homomorphism
with unchanged residue field and ramification index one. The fraction
field map is surjective modulo the congruence units for any nonzero
ideal. The converse membership test needs only locality.
-/

@[expose] public section

noncomputable section

open IsLocalRing IsDiscreteValuationRing

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsDiscreteValuationRing A]

variable {K L : Type*} [Field K] [Field L] [Algebra A K] [Algebra B L]
    [IsFractionRing A K] [IsFractionRing B L]
    (f : A →+* B) [IsLocalHom f] (g : K →+* L)
    (hc : ∀ a, g (algebraMap A K a) = algebraMap B L (f a))

include hc in
/-- A fraction is integral when its image is integral in the extension. -/
theorem integer_of_map_fraction (x : K) (b : B) (he : g x = algebraMap B L b) :
    ∃ a : A, algebraMap A K a = x := by
  by_cases hx : x = 0
  · exact ⟨0, (map_zero _).trans hx.symm⟩
  obtain h | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger A x
  · exact h
  have hm : f a * b = 1 := by
    apply IsFractionRing.injective B L
    rw [map_mul, ← hc, ha, ← he, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
  have hu := isUnit_of_map_unit f a (isUnit_of_dvd_one ⟨b, hm.symm⟩)
  refine ⟨↑hu.unit⁻¹, ?_⟩
  have he' : algebraMap A K ↑hu.unit⁻¹ * algebraMap A K a = 1 := by
    rw [← map_mul, show ↑hu.unit⁻¹ * a = (1 : A) from hu.unit.inv_mul, map_one]
  rw [ha] at he'
  exact (eq_inv_of_mul_eq_one_left he').trans (inv_inv x)

include hc in
/-- A nonzero ideal contracts back to itself. -/
theorem mem_ideal_of_map_mem (I : Ideal A) (hI : I ≠ ⊥) (x : A)
    (hx : f x ∈ I.map f) : x ∈ I := by
  obtain ⟨p, hp⟩ := exists_irreducible A
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible hI hp
  rw [hn, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hx
  obtain ⟨b, hb⟩ := hx
  have hr : algebraMap A K (p ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (pow_ne_zero n hp.ne_zero)
  have he : g (algebraMap A K x / algebraMap A K (p ^ n)) = algebraMap B L b := by
    rw [map_div₀, div_eq_iff (map_ne_zero_iff _ g.injective |>.mpr hr), hc, hc, hb,
      map_mul, mul_comm]
  obtain ⟨a, ha⟩ := integer_of_map_fraction f g hc _ b he
  rw [hn, Ideal.mem_span_singleton]
  refine ⟨a, IsFractionRing.injective A K ?_⟩
  rw [map_mul, mul_comm]
  exact ((eq_div_iff hr).mp ha).symm

include hc in
/-- A fraction mapping to a congruence unit is a congruence unit downstairs. -/
theorem exists_congruent_of_map (I : Ideal A) (hI : I ≠ ⊥)
    (a : Kˣ) (b : Bˣ) (he : g (a : K) = algebraMap B L (b : B))
    (hb : (b : B) - 1 ∈ I.map f) :
    ∃ c : Aˣ, algebraMap A K (c : A) = (a : K) ∧ (c : A) - 1 ∈ I := by
  obtain ⟨c, h⟩ := integer_of_map_fraction f g hc _ b he
  have he' : f c = (b : B) := IsFractionRing.injective B L (by rw [← hc, h, he])
  have hu : IsUnit c := isUnit_of_map_unit f c (he'.symm ▸ b.isUnit)
  refine ⟨hu.unit, h, mem_ideal_of_map_mem f g hc I hI (c - 1) ?_⟩
  rwa [map_sub, he', map_one]

variable [IsDomain B] [IsDiscreteValuationRing B]
    (hm : (maximalIdeal A).map f = maximalIdeal B)
    (hs : Function.Surjective (ResidueField.map f))

include hc hm hs in
/-- Every fraction upstairs is a downstairs fraction times a congruence unit.
This is the surjectivity needed for the local term on a Nisnevich neighbourhood. -/
theorem exists_fraction_mul_congruent (I : Ideal A) (hI : I ≠ ⊥) (t : Lˣ) :
    ∃ a : Kˣ, ∃ b : Bˣ, (t : L) = g (a : K) * algebraMap B L (b : B) ∧
      (b : B) - 1 ∈ I.map f := by
  obtain ⟨p, hp⟩ := exists_irreducible A
  have hp' := irreducible_map_of_maximalIdeal_eq f hm hp
  obtain ⟨n, u, hu⟩ := exists_units_eq_smul_zpow_of_irreducible hp' t.ne_zero
  obtain ⟨a, b, he, hb⟩ := exists_unit_mul_congruent f hm hs I hI u
  have ha : algebraMap A K (a : A) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr a.ne_zero
  have hpK : algebraMap A K p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hp.ne_zero
  refine ⟨Units.mk0 (algebraMap A K (a : A) * algebraMap A K p ^ n)
    (mul_ne_zero ha (zpow_ne_zero _ hpK)), b, ?_, hb⟩
  rw [hu, Units.smul_def, Algebra.smul_def, he, map_mul, Units.val_mk0, map_mul,
    map_zpow₀, hc, hc, mul_right_comm]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
