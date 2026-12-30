/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.PointDerivation

/-! # Differentiation after clearing powers of a fixed parameter -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k C E B F : Type*} [Field k] [CommRing C] [CommRing E] [CommRing B] [Field F]
  [Algebra k C] [Algebra k E] [Algebra k B] [Algebra k F]

/-- A derivation killing an element kills all its powers. -/
lemma PointLeibniz.pow_zero {φ : E →ₐ[k] F} {d : E →ₗ[k] F}
    (hd : PointLeibniz φ d) {u : E} (hu : d u = 0) (n : ℕ) : d (u ^ n) = 0 := by
  induction n with
  | zero => simpa using hd.scalar 1
  | succ n ih => rw [pow_succ, hd, hu, ih, mul_zero, mul_zero, add_zero]

/-- Extend a derivation of the reciprocal chart to the first chart. The
ambient ring can be a product of fields, so only the denominator at the
chosen point is required to be nonzero. -/
theorem overlap_derivation (l : C →ₐ[k] B) (r : E →ₐ[k] B) (ev : B →ₐ[k] F)
    (hr : Function.Injective r) (u : E) (hn : ev (r u) ≠ 0)
    (h : ∀ x, ∃ (n : ℕ) (y : E), r y = r u ^ n * l x)
    {d : E →ₗ[k] F} (hd : PointLeibniz (ev.comp r) d) (hu : d u = 0) :
    ∃ D : C →ₗ[k] F, PointLeibniz (ev.comp l) D ∧
      ∀ (x : C) (n : ℕ) (y : E), r y = r u ^ n * l x → ev (r u) ^ n * D x = d y := by
  choose a b hb using h
  let v := ev (r u)
  let f (x : C) := d (b x) / v ^ a x
  have hmul (m : ℕ) (y : E) : d (u ^ m * y) = v ^ m * d y := by
    rw [hd, hd.pow_zero hu, mul_zero, add_zero, map_pow]
    rfl
  have hf (x : C) (n : ℕ) (y : E) (he : r y = r u ^ n * l x) : v ^ n * f x = d y := by
    have eq : u ^ n * b x = u ^ a x * y := by
      apply hr
      rw [map_mul, map_mul, map_pow, map_pow, hb, he, mul_left_comm]
    have he' := congrArg d eq
    rw [hmul, hmul] at he'
    unfold f
    rw [← mul_div_assoc, he', mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  have hadd (x y : C) : f (x + y) = f x + f y := by
    have he : r (u ^ a y * b x + u ^ a x * b y) = r u ^ (a x + a y) * l (x + y) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hb, hb, map_add, pow_add]
      ring
    apply mul_left_cancel₀ (pow_ne_zero (a x + a y) hn)
    change v ^ (a x + a y) * _ = v ^ (a x + a y) * _
    rw [hf _ _ _ he, map_add, hmul, hmul, ← hf _ _ _ (hb x), ← hf _ _ _ (hb y), pow_add]
    ring
  have hsmul (c : k) (x : C) : f (c • x) = c • f x := by
    have he : r (c • b x) = r u ^ a x * l (c • x) := by
      rw [map_smul, hb, map_smul, mul_smul_comm]
    apply mul_left_cancel₀ (pow_ne_zero (a x) hn)
    change v ^ a x * _ = v ^ a x * _
    rw [hf _ _ _ he, map_smul, mul_smul_comm, hf _ _ _ (hb x)]
  let D : C →ₗ[k] F := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  refine ⟨D, ?_, hf⟩
  intro x y
  have he : r (b x * b y) = r u ^ (a x + a y) * l (x * y) := by
    rw [map_mul, hb, hb, map_mul, pow_add, mul_mul_mul_comm]
  apply mul_left_cancel₀ (pow_ne_zero (a x + a y) hn)
  change v ^ (a x + a y) * f (x * y) = v ^ (a x + a y) * (ev (l x) * f y + ev (l y) * f x)
  rw [hf _ _ _ he, hd, ← hf _ _ _ (hb x), ← hf _ _ _ (hb y), AlgHom.comp_apply,
    AlgHom.comp_apply, hb, hb, map_mul, map_mul, map_pow, map_pow, pow_add]
  unfold v
  ring

end Algebra.CurveCovers
