/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorDVRCoordinates

/-! # Leading terms of a pair of fractions whose sum is one -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.DVR

open IsDiscreteValuationRing IsLocalRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {π : R} (hπ : Irreducible π)

/-- The order in the discrete valuation ring. -/
def ord (a : Fˣ) : ℤ := (coordinates F hπ a).2.toAdd

/-- The unit left after removing the exact power of the uniformizer. -/
def unitPart : Fˣ →* Rˣ :=
  (MonoidHom.fst _ _).comp (coordinates F hπ).toMonoidHom

/-- Leading coefficient in the residue field. -/
def angular : Fˣ →* (ResidueField R)ˣ := (residueUnit R).comp (unitPart F hπ)

theorem ord_mul (a b : Fˣ) : ord F hπ (a * b) = ord F hπ a + ord F hπ b := by
  unfold ord
  rw [map_mul]
  rfl

theorem unitPart_mul_pow (a : Fˣ) :
    unitInField R F (unitPart F hπ a) * uniformizer F hπ ^ ord F hπ a = a :=
  (coordinates F hπ).symm_apply_apply a

theorem ord_unit (a : Rˣ) : ord F hπ (unitInField R F a) = 0 := by
  rw [ord, coordinates_unit]
  rfl

theorem ord_uniformizer : ord F hπ (uniformizer F hπ) = 1 := by
  rw [ord, coordinates_uniformizer]
  rfl

theorem angular_unit (a : Rˣ) :
    angular F hπ (unitInField R F a) = residueUnit R a := by
  change residueUnit R (coordinates F hπ (unitInField R F a)).1 = _
  rw [coordinates_unit]

theorem angular_uniformizer : angular F hπ (uniformizer F hπ) = 1 := by
  change residueUnit R (coordinates F hπ (uniformizer F hπ)).1 = _
  rw [coordinates_uniformizer]
  exact map_one _

/-- Removing a common pole from a single fraction. -/
theorem clear_order (a : Fˣ) (t : ℤ) (ht : 0 ≤ ord F hπ a + t) :
    (a : F) * algebraMap R F π ^ t =
      algebraMap R F ((unitPart F hπ a : R) * π ^ (ord F hπ a + t).toNat) := by
  have he : assemble F hπ (unitPart F hπ a, Multiplicative.ofAdd (ord F hπ a)) = a :=
    (coordinates F hπ).symm_apply_apply a
  have hh := assemble_clear F hπ (unitPart F hπ a) _ _ ht
  rwa [he] at hh

include hπ in
private theorem residue_power (n : ℤ) (hn : 0 ≤ n) :
    residue R (π ^ n.toNat) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · rw [ite_eq_left h, h, Int.toNat_zero, pow_zero, map_one]
  · have he : residue R π = 0 :=
      not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit π).mp hπ.not_isUnit)
    rw [ite_eq_right h, map_pow, he, zero_pow (show n.toNat ≠ 0 by omega)]

private theorem residue_term (a : Fˣ) (t : ℤ) (ht : 0 ≤ ord F hπ a + t) :
    residue R ((unitPart F hπ a : R) * π ^ (ord F hπ a + t).toNat) =
      if ord F hπ a + t = 0 then (angular F hπ a : ResidueField R) else 0 := by
  rw [map_mul, residue_power hπ _ ht, mul_ite, mul_one, mul_zero]
  rfl

/-- Leading terms agree after clearing a common denominator. -/
theorem leading_pair (a b : Fˣ) (h : (a : F) + (b : F) = 1) (t : ℤ) (ht : 0 ≤ t)
    (ha : 0 ≤ ord F hπ a + t) (hb : 0 ≤ ord F hπ b + t) :
    (if ord F hπ a + t = 0 then (angular F hπ a : ResidueField R) else 0) +
      (if ord F hπ b + t = 0 then (angular F hπ b : ResidueField R) else 0) =
      if t = 0 then 1 else 0 := by
  have he : (unitPart F hπ a : R) * π ^ (ord F hπ a + t).toNat +
      (unitPart F hπ b : R) * π ^ (ord F hπ b + t).toNat = π ^ t.toNat := by
    apply IsFractionRing.injective R F
    rw [map_add, ← clear_order F hπ a t ha, ← clear_order F hπ b t hb, ← add_mul,
      h, one_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg ht]
  rw [← residue_term F hπ a t ha, ← residue_term F hπ b t hb,
    ← map_add, he, residue_power hπ _ ht]

end AlgebraicGeometry.RingMilnor.DVR
