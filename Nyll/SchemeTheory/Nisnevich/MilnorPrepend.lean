/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSteinberg
public import Nyll.SchemeTheory.Nisnevich.MilnorFunctor
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Left multiplication by a one-symbol -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Insert a fixed unit at the front of each symbol. -/
def prepend (x : Rˣ) : K R n →+ K R (n + 1) :=
  descend (fun a => symbol (Fin.cons x a))
    (fun a i y z => by
      rw [Fin.cons_update, Fin.cons_update, Fin.cons_update, symbol_mul])
    (fun a i j h ha => by
      apply symbol_steinberg _ i.succ j.succ (Fin.succ_injective _ |>.ne h)
      rwa [Fin.cons_succ, Fin.cons_succ])
    (fun a h => symbol_empty _ h)

theorem prepend_symbol (x : Rˣ) (a : Fin n → Rˣ) :
    prepend x (symbol a) = symbol (Fin.cons x a) :=
  descend_symbol _ _ _ _ _

theorem prepend_mul (x y : Rˣ) (b : K R n) :
    prepend (x * y) b = prepend x b + prepend y b := by
  have he : prepend (n := n) (x * y) = prepend x + prepend y := by
    apply hom_ext
    intro a
    rw [AddMonoidHom.add_apply, prepend_symbol, prepend_symbol, prepend_symbol]
    simpa only [Fin.update_cons_zero] using symbol_mul (Fin.cons x a) 0 x y
  exact DFunLike.congr_fun he b

theorem prepend_one (b : K R n) : prepend 1 b = 0 := by
  have h := prepend_mul 1 1 b
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem prepend_zpow (x : Rˣ) (m : ℤ) (b : K R n) :
    prepend (x ^ m) b = m • prepend x b := by
  let p : Additive Rˣ →+ K R (n + 1) :=
    ⟨⟨fun y => prepend y.toMul b, prepend_one b⟩, fun y z => prepend_mul y.toMul z.toMul b⟩
  exact map_zsmul p m (Additive.ofMul x)

theorem prepend_steinberg (x y : Rˣ) (h : (x : R) + (y : R) = 1) (b : K R n) :
    prepend x (prepend y b) = 0 := by
  have he : (prepend x).comp (prepend (n := n) y) = 0 := by
    apply hom_ext
    intro a
    rw [AddMonoidHom.comp_apply, prepend_symbol, prepend_symbol, AddMonoidHom.zero_apply]
    apply symbol_steinberg _ 0 (Fin.succ 0) (Fin.succ_ne_zero _).symm
    rwa [Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
  exact DFunLike.congr_fun he b

variable {F : Type u} [Field F]

theorem prepend_neg_self (x : Fˣ) (b : K F n) : prepend x (prepend (-x) b) = 0 :=
  neg_self_of_steinberg (fun a c => prepend a (prepend c b))
    (fun a c d => prepend_mul a c _) (fun a c d => by rw [prepend_mul c d, map_add])
    (fun a c h => prepend_steinberg a c h b) x

theorem prepend_anti (x y : Fˣ) (b : K F n) :
    prepend x (prepend y b) = -prepend y (prepend x b) :=
  anti_of_steinberg (fun a c => prepend a (prepend c b))
    (fun a c d => prepend_mul a c _) (fun a c d => by rw [prepend_mul c d, map_add])
    (fun a c h => prepend_steinberg a c h b) x y

end AlgebraicGeometry.RingMilnor
