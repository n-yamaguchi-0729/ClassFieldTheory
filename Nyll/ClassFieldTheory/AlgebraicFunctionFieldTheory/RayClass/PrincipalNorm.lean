/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.NormCongruence
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedPowers

/-! # Norms of principal units for finite extensions of function fields -/

public section

open AlgebraicCurve
open scoped AlgebraicCurve.Place

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- For depth one there is no ramification factor. A power of the
characteristic reaches the required depth upstairs and is coprime to
the residue field exponent downstairs. -/
theorem localNorm_mem_principal (w : Place k L) (x : w.adicCompletionˣ)
    (hx : x ∈ localHigherUnitGroup w 1) :
    IdeleGroup.localNorm (K := K) w x ∈ localHigherUnitGroup (w.restrict K) 1 := by
  let v := w.restrict K
  let n := w.ramificationIndex K
  let y := IdeleGroup.localNorm (K := K) w x
  have hu : y ∈ localHigherUnitGroup v 0 := by
    apply localNorm_mem_higherUnit w 0 x
    rw [mul_zero]
    exact localHigherUnitGroup_antitone w (Nat.zero_le _) hx
  have hp : y ^ ringChar k ^ n ∈ localHigherUnitGroup v 1 := by
    rw [show y = IdeleGroup.localNorm (K := K) w x from rfl, ← map_pow]
    apply localNorm_mem_higherUnit w 1
    rw [mul_one]
    exact pow_char_mem w hx n
  let q := QuotientGroup.mk' (localHigherUnitGroup v 1)
  have he : q y = 1 := by
    apply (pow_eq_one_iff_of_coprime ((coprime_residue_card_sub_one v).pow_right n)).mp
    rw [← map_pow q, ← map_pow q]
    exact ⟨(QuotientGroup.eq_one_iff _).mpr (pow_residue_card_sub_one_mem v hu),
      (QuotientGroup.eq_one_iff _).mpr hp⟩
  exact (QuotientGroup.eq_one_iff y).mp he

end FunctionField.RayClass
