/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferLinearization

/-!
# Independence of the generator for a normal extension of prime degree

The difference of the two transfers is killed by the prime degree.
On each symbol, linearization over a suitable extension kills the same
difference by a second integer coprime to that prime. This is the first
independence step in Kato's proof of transitivity.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Module

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    (b : PowerBasis F E) {n : ℕ}

theorem eq_of_smul_eq_coprime {A : Type v} [AddCommGroup A] {a b : A} {r s : ℕ}
    (h : r.Coprime s) (hr : r • a = r • b) (hs : s • a = s • b) : a = b := by
  obtain ⟨m, k, e⟩ := h.isCoprime
  calc
    a = (m * (r : ℤ) + k * (s : ℤ)) • a := by rw [e, one_smul]
    _ = (m * (r : ℤ) + k * (s : ℤ)) • b := by
      simp only [add_smul, mul_smul, natCast_zsmul, hr, hs]
    _ = b := by rw [e, one_smul]

variable [FiniteDimensional F E] [Normal F E] (hp : (finrank F E).Prime)
    (c : PowerBasis F E)

include hp

theorem transfer_eq_symbol_of_prime (u : Fin (n + 1) → Eˣ) :
    transfer b (toMilnorRing E (n + 1) (symbol u)) =
      transfer c (toMilnorRing E (n + 1) (symbol u)) := by
  obtain ⟨H, _, _, _, hd, hs⟩ := exists_coprime_linearSymbols b hp u
  exact eq_of_smul_eq_coprime hd (smul_transfer_eq b c _)
    (smul_transfer_eq_of_coprime b c hd _ hs)

theorem transfer_eq_of_prime : transfer b = transfer c := by
  apply ring_ext
  intro m
  cases m with
  | zero =>
    intro x
    rw [toMilnorRing_zero_degree, map_zsmul, map_zsmul,
      (isMilnorNorm_transfer b).map_one, (isMilnorNorm_transfer c).map_one]
  | succ n =>
    have he : (transfer b).comp (toMilnorRing E (n + 1)) =
        (transfer c).comp (toMilnorRing E (n + 1)) :=
      hom_ext (fun u => transfer_eq_symbol_of_prime b hp c u)
    exact DFunLike.congr_fun he

end AlgebraicGeometry.RingMilnor.BassTate
