/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.Etale.EtaleSplitting
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Trivial action of finite-field Frobenius on a Kummer algebra -/

public section

universe u

open Polynomial

namespace AdjoinRoot

variable {R F : Type u} [CommRing R] [Field F] [Fintype F]

/-- The full geometric fibre of the roots-of-unity cover is fixed
if and only if the field size is one modulo the order of the roots. -/
theorem frobenius_fixed_iff_dvd (φ : R →+* F) (L : Type u) [Field L] [Algebra F L]
    [IsSepClosure F L] [IsSepClosed L] (n : ℕ) (hn : IsUnit (n : R)) :
    let P : R[X] := X ^ n - C 1
    let i := (algebraMap F L).comp φ
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
    (∀ ψ : AdjoinRoot P →+* L, ψ.comp (of P) = i → σ.toRingHom.comp ψ = ψ) ↔
      n ∣ Nat.card F - 1 := by
  intro P i σ
  have hu : IsUnit (n : L) := by simpa only [map_natCast] using hn.map i
  have : NeZero (n : L) := ⟨hu.ne_zero⟩
  have : NeZero n := .of_neZero_natCast L
  have hf (x : L) : σ x = x ^ (Nat.card F - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos, Nat.card_eq_fintype_card]
    rfl
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L n
    have he : P.eval₂ i ζ = 0 := by
      simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hζ.pow_eq_one, map_one, sub_self]
    let ψ := lift i ζ he
    have hh := DFunLike.congr_fun (h ψ (lift_comp_of he)) (root P)
    change σ (ψ (root P)) = ψ (root P) at hh
    rw [show ψ (root P) = ζ from lift_root he, hf] at hh
    exact (hζ.pow_eq_one_iff_dvd _).mp (mul_right_cancel₀ (hζ.ne_zero (NeZero.ne n))
      (hh.trans (one_mul _).symm))
  · intro hd ψ hψ
    apply ringHom_ext
    · rw [RingHom.comp_assoc, hψ]
      exact RingHom.ext fun a ↦ σ.commutes (φ a)
    · have ht : root P ^ n = 1 := by
        simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, map_one, sub_eq_zero] using
          eval₂_root P
      change σ (ψ (root P)) = _
      obtain ⟨m, hm⟩ := hd
      rw [hf, hm, pow_mul, ← map_pow, ht, map_one, one_pow, one_mul]

end AdjoinRoot
