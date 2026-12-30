/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenPeriodic

/-! # A telescoping identity for two-periodic determinants -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Module.FiniteLength
open scoped TensorProduct

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Det

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "k" => ResidueField R
local notation "δ" => Module.FiniteLength.determinant R
local notation "ℓ" => moduleLength R

variable {T M N E F C P : Type u} [AddCommGroup T] [Module R T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup C] [Module R C] [AddCommGroup P] [Module R P]

/-- A ratio of the two determinant vectors of a module with given kernel and cokernel.
The sign uses the length of the common kernel and the length of the middle module. -/
def IsRatio (s : Seq R T M E) (r : Seq R E M C)
    (x : δ T) (y : δ E) (w : δ C) (d : kˣ) : Prop :=
  s.join x y = ((-1 : k) ^ (ℓ T * ℓ M) * d.val) • r.join y w

theorem exists_ratio (s : Seq R T M E) (r : Seq R E M C)
    {x : δ T} {y : δ E} {w : δ C} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    ∃ d : kˣ, IsRatio s r x y w d := by
  obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one (finrank_determinant_eq_one s.mid)
    (r.join_ne_zero hy hw) (s.join x y)
  have hn : d ≠ 0 := fun h => (s.join_ne_zero hx hy)
    (hd.symm.trans (by rw [h, zero_smul]))
  let u : kˣ := (-1 : kˣ) ^ (ℓ T * ℓ M)
  refine ⟨u⁻¹ * Units.mk0 d hn, ?_⟩
  have hu : u.val = (-1 : k) ^ (ℓ T * ℓ M) := by
    unfold u
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  unfold IsRatio
  rw [← hu, ← Units.val_mul, mul_inv_cancel_left]
  exact hd.symm

private theorem sign_eq {L : Type u} [Field L] (r e f : ℕ) :
    (-1 : L) ^ (r * (r + e)) * (-1) ^ ((r + e) * (r + f)) =
      (-1) ^ (e * f) * ((-1) ^ r * (-1) ^ (r * (r + f))) := by
  rw [← pow_add, ← pow_add, ← pow_add,
    show r * (r + e) + (r + e) * (r + f) =
      2 * (r * r + r * e) + (r * f + e * f) by ring,
    show e * f + (r + r * (r + f)) = r * (r + 1) + (r * f + e * f) by ring,
    pow_add, pow_add _ (r * (r + 1)),
    (even_two.mul_right _).neg_one_pow, (Nat.even_mul_succ_self r).neg_one_pow]

private theorem cancel_sign {L : Type u} [Field L] {r e f : ℕ} {u v d : Lˣ}
    (h : ((-1 : L) ^ (r * (r + e)) * u.val) *
        ((-1) ^ ((r + e) * (r + f)) * d.val) =
      (-1) ^ (e * f) * ((-1) ^ r * ((-1) ^ (r * (r + f)) * v.val))) :
    u * d = v := by
  apply Units.ext
  rw [Units.val_mul]
  apply mul_left_cancel₀ (show
    (-1 : L) ^ (r * (r + e)) * (-1) ^ ((r + e) * (r + f)) ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  rw [mul_mul_mul_comm, h, sign_eq]
  ac_rfl

/-- In a three-by-three exact diagram with an anticommuting top left square,
the periodic determinant carries the ratio for one axis to that for the other. -/
theorem ratio_compare (s : Seq R T M E) (r : Seq R E M C)
    (t : Seq R T N F) (b : Seq R F N C) (v : Seq R M P N) (h : Seq R N P M)
    {φ ψ : P →ₗ[R] P} (e : v.i.comp h.p = φ) (f : h.i.comp v.p = ψ)
    (he : Function.Exact φ ψ) (hf : Function.Exact ψ φ)
    (h₁ : h.i.comp (-t.i) = v.i.comp s.i) (h₂ : h.p.comp v.i = r.i.comp s.p)
    (h₃ : b.i.comp t.p = v.p.comp h.i) (h₄ : b.p.comp v.p = r.p.comp h.p)
    {x : δ T} {y : δ E} {z : δ F} {w : δ C} {u d : kˣ}
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hu : IsRatio s r x y w u) (hd : IsRatio t b x z w d) :
    u * periodicDeterminant φ ψ he hf v.mid = d := by
  have g := s.grid h b t.flip v r h₁ h₂ h₃ h₄ x y z w
  unfold IsRatio at hu hd
  rw [t.join_flip, hu, hd, v.join_smul, h.join_smul, h.join_smul,
    v.compare h e f he hf, smul_smul, smul_smul, smul_smul] at g
  have hg := smul_left_injective k (h.join_ne_zero (b.join_ne_zero hz hw)
    (r.join_ne_zero hy hw)) g
  rw [s.length, t.length, mul_assoc ((-1 : k) ^ (ℓ E * ℓ F))] at hg
  exact cancel_sign hg

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
