/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ResidueExponent
public import Nyll.EtaleFundamentalGroups.CoveringData.SplittingRule
import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Degree.FrobeniusFixedField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # The quadratic constant field test on finite-field points -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

namespace HigherDimensionalClassFieldTheory.Wiesend

/-- Splitting of the constant extension adjoining a square root of `-1`. -/
def quadraticConstants (X : Scheme.{u}) : SplittingRule X where
  splits {F} _ _ _ := IsSquare (-1 : F)

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

private theorem even_iff_pow_ne_three {q : ℕ} (hq : q % 4 = 3) (n : ℕ) :
    Even n ↔ q ^ n % 4 ≠ 3 := by
  have h : (q : ZMod 4) = -1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, hq]
    decide
  rw [← ZMod.val_natCast, Nat.cast_pow, h]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    exact iff_of_true he (by decide)
  · rw [ho.neg_one_pow]
    exact iff_of_false (Nat.not_even_iff_odd.mpr ho) (by decide)

include p in
/-- For ground field size `3 mod 4`, the kernel of the degree modulo
two gives exactly the quadratic splitting predicate. -/
theorem quadraticConstants_effective (hk : Nat.card k % 4 = 3) :
    (quadraticConstants X).Effective z := by
  let d := (profiniteDegree p z).comp (TopologicalAbelianization.mkₜ _)
  let χ := (zHatReductionMul 2 (by decide)).comp d
  refine ⟨ker χ, ?_⟩
  intro E _ _ x g hg
  let := Fintype.ofFinite E
  obtain ⟨n, _, hq, he⟩ := degree_of_frobenius p z x g hg
  rw [mem_ker, ← Multiplicative.toAdd.injective.eq_iff]
  change zHatReduction 2 _ (profiniteDegree p z (TopologicalAbelianization.mk _ g)).toAdd = 0 ↔
    IsSquare (-1 : E)
  rw [he, zHatReduction_intCast, Int.cast_natCast, ZMod.natCast_eq_zero_iff_even,
    FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hq]
  exact even_iff_pow_ne_three hk n

end HigherDimensionalClassFieldTheory.Wiesend
