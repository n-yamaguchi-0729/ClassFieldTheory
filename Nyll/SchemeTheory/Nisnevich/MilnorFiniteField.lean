/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorPrepend
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Higher Milnor groups of a finite field

Fix a generator `g` of the units. If the square of its one-symbol were
nonzero, the kernel of pairing with `g` would be a finite group of units
stable under translation by one. Surjectivity of this translation gives
a contradiction.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

variable {F : Type u} [Field F] [Finite F] {n : ℕ}

private theorem prepend_generator_twice (g : Fˣ) (hg : ∀ a, a ∈ Subgroup.zpowers g) (z : K F n) :
    prepend g (prepend g z) = 0 := by
  let P (a b : Fˣ) := prepend a (prepend b z)
  have hneg : P (-1) g = P g g := by
    have h := prepend_neg_self g z
    rw [← neg_one_mul g, prepend_mul, map_add, prepend_anti g (-1)] at h
    exact (neg_add_eq_zero.mp h)
  by_contra h
  let S := {a : Fˣ // P a g = 0}
  have hstep (a : S) : ∃ b : S, (b.val : F) = 1 + (a.val : F) := by
    have hz : 1 + (a.val : F) ≠ 0 := by
      intro he
      have ha : a.val = -1 := Units.ext (eq_neg_of_add_eq_zero_right he)
      exact h (hneg.symm.trans ((congrArg (P · g) ha.symm).trans a.property))
    let b := Units.mk0 (1 + (a.val : F)) hz
    have hleft : P (-a.val) g = P g g := by
      rw [← neg_one_mul]
      refine (prepend_mul _ _ _).trans ?_
      change P (-1) g + P a.val g = _
      rw [a.property, add_zero, hneg]
    have hb : P (-a.val) b = 0 := prepend_steinberg _ _
      (show -(a.val : F) + (1 + (a.val : F)) = 1 by rw [add_comm 1, neg_add_cancel_left]) _
    have hbg : P b g = 0 := by
      obtain ⟨m, hm⟩ := hg b
      change g ^ m = b at hm
      rw [← hm] at hb ⊢
      change prepend (-a.val) (prepend (g ^ m) z) = 0 at hb
      rw [prepend_zpow, map_zsmul] at hb
      exact (prepend_zpow _ _ _).trans ((congrArg (m • ·) hleft.symm).trans hb)
    exact ⟨⟨b, hbg⟩, rfl⟩
  choose t ht using hstep
  have hi : Function.Injective t := by
    intro a b he
    exact Subtype.ext (Units.ext (add_left_cancel
      ((ht a).symm.trans ((congrArg (fun c : S => (c.val : F)) he).trans (ht b)))))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi ⟨1, prepend_one _⟩
  have he := ht a
  rw [ha] at he
  exact a.val.ne_zero (add_left_cancel ((show 1 + (a.val : F) = 1 from he.symm).trans
    (add_zero _).symm))

theorem prepend_twice_finite (a b : Fˣ) (z : K F n) :
    prepend a (prepend b z) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨i, hi⟩ := hg a
  obtain ⟨j, hj⟩ := hg b
  change g ^ i = a at hi
  change g ^ j = b at hj
  rw [← hi, ← hj, prepend_zpow, prepend_zpow, map_zsmul,
    prepend_generator_twice g hg, smul_zero, smul_zero]

theorem eq_zero_of_finite (x : K F (n + 2)) : x = 0 := by
  have h : AddMonoidHom.id (K F (n + 2)) = 0 := by
    apply hom_ext
    intro a
    rw [AddMonoidHom.id_apply, AddMonoidHom.zero_apply, ← Fin.cons_self_tail a,
      ← prepend_symbol, ← Fin.cons_self_tail (Fin.tail a), ← prepend_symbol]
    exact prepend_twice_finite _ _ _
  exact DFunLike.congr_fun h x

end AlgebraicGeometry.RingMilnor
