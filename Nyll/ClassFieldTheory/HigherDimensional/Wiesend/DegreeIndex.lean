/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.QuotientGroup

/-! # The degree criterion for finite index

The degree image need not be all of ℤ. Its index accounts for the constant
field, and the other factor is the index on degree zero (Kerz–Schmidt, §8).
-/

public section

namespace HigherDimensionalClassFieldTheory

variable {A : Type*} [AddCommGroup A] (d : A →+ ℤ) (H : AddSubgroup A)

/-- The index formula including the index of the full degree image. -/
theorem index_mul_degree_index :
    H.index * d.range.index = H.relIndex d.ker * (H.map d).index := by
  rw [AddSubgroup.index_map, ← mul_assoc, ← AddSubgroup.relIndex_sup_left d.ker H,
    AddSubgroup.relIndex_mul_index le_sup_left]

private theorem int_index_ne_zero_iff (D : AddSubgroup ℤ) :
    D.index ≠ 0 ↔ D ≠ ⊥ := by
  constructor
  · rintro h rfl
    simp only [AddSubgroup.index_bot, Nat.card_eq_zero_of_infinite, ne_eq, not_true_eq_false] at h
  · intro h
    obtain ⟨a, ha⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp h
    have hne : a.val ≠ 0 := fun e ↦ ha (Subtype.ext e)
    apply ne_zero_of_dvd_ne_zero _ (AddSubgroup.index_dvd_of_le
      (AddSubgroup.zmultiples_le.mpr a.property))
    rwa [Int.index_zmultiples, Int.natAbs_ne_zero]

/-- An open subgroup in the geometric case has finite index as soon as it
has finite index on degree zero and contains a class of nonzero degree.
The equivalence itself is purely algebraic. -/
theorem finite_quotient_iff_degree (hd : d.range ≠ ⊥) :
    Finite (A ⧸ H) ↔ H.relIndex d.ker ≠ 0 ∧ H.map d ≠ ⊥ := by
  rw [← AddSubgroup.finiteIndex_iff_finite_quotient, AddSubgroup.finiteIndex_iff,
    ← int_index_ne_zero_iff, ← mul_ne_zero_iff, ← index_mul_degree_index,
    mul_ne_zero_iff, and_iff_left ((int_index_ne_zero_iff _).mpr hd)]

end HigherDimensionalClassFieldTheory
