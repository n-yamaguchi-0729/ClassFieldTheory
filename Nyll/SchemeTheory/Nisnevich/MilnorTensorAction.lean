/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorOperators
public import StacksFrontier.AlgebraicGeometry.Chow.KeyLemma.MilnorKSymbols

/-!
# Milnor ring actions from degree-raising symbol operations

Each family of additive symbol operators acts on the product of its
graded pieces. Applying the action to a degree-zero vector recovers
the ordered evaluation of the corresponding symbol.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

namespace SymbolOperators

variable {F : Type u} [Field F] {G : ℕ → Type v} [∀ n, AddCommGroup (G n)]
    (p : SymbolOperators F G)

/-- Shift a sequence of homogeneous elements by acting on each coordinate. -/
def shift (a : Fˣ) : AddMonoid.End (∀ n, G n) where
  toFun f
    | 0 => 0
    | n + 1 => p.act n a (f n)
  map_zero' := by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact map_zero _
  map_add' f g := by
    funext n
    cases n with
    | zero => exact (zero_add _).symm
    | succ n => exact map_add _ _ _

theorem shift_zero (a : Fˣ) (f : (∀ n, G n)) : p.shift a f 0 = 0 := rfl

theorem shift_succ (a : Fˣ) (f : (∀ n, G n)) (n : ℕ) :
    p.shift a f (n + 1) = p.act n a (f n) := rfl

theorem shift_mul (a b : Fˣ) : p.shift (a * b) = p.shift a + p.shift b := by
  apply AddMonoidHom.ext
  intro f
  funext n
  cases n with
  | zero => exact (zero_add _).symm
  | succ n => exact p.mul n a b _

theorem shift_steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
    p.shift a * p.shift b = 0 := by
  apply AddMonoidHom.ext
  intro f
  funext n
  match n with
  | 0 => rfl
  | 1 => exact map_zero (p.act 0 a)
  | n + 2 => exact p.steinberg n a b h _

/-- The additive action of degree-one generators. -/
def shiftHom : Additive Fˣ →+ AddMonoid.End (∀ n, G n) where
  toFun a := p.shift a.toMul
  map_zero' := by
    apply AddMonoidHom.ext
    intro f
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      have e := p.mul n 1 1 (f n)
      rw [one_mul] at e
      exact (add_left_cancel ((add_zero _).trans e)).symm
  map_add' a b := p.shift_mul a.toMul b.toMul

/-- Extend the shifts from generators to tensors. -/
def tensorAction : MilnorKTensorAlgebra F →ₐ[ℤ] AddMonoid.End (∀ n, G n) :=
  TensorAlgebra.lift ℤ p.shiftHom.toIntLinearMap

theorem tensorAction_generator (a : Fˣ) :
    p.tensorAction (TensorAlgebra.ι ℤ (Additive.ofMul a)) = p.shift a :=
  TensorAlgebra.lift_ι_apply _ _

theorem tensorAction_steinberg {x : MilnorKTensorAlgebra F}
    (hx : x ∈ milnorKSteinbergIdeal F) : p.tensorAction x = 0 := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [map_mul, tensorAction_generator, tensorAction_generator]
    exact p.shift_steinberg _ _ (add_sub_cancel _ _)
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | left_absorb a x _ hx => rw [map_mul, hx, mul_zero]
  | right_absorb a x _ hx => rw [map_mul, hx, zero_mul]

/-- The action of the Milnor K-ring on the graded product. -/
def ringAction : MilnorKRing F →+* AddMonoid.End (∀ n, G n) :=
  (milnorKSteinbergIdeal F).ringCon.lift p.tensorAction.toRingHom (by
    intro x y h
    rw [RingCon.ker_apply]
    exact sub_eq_zero.mp ((map_sub p.tensorAction x y).symm.trans
      (p.tensorAction_steinberg (((milnorKSteinbergIdeal F).rel_iff x y).mp h))))

theorem ringAction_symbol (a : Fˣ) : p.ringAction (milnorKSymbol F a) = p.shift a :=
  p.tensorAction_generator a

theorem ringAction_symbol_mul (a : Fˣ) (x : MilnorKRing F) (f : (∀ n, G n)) (n : ℕ) :
    p.ringAction (milnorKSymbol F a * x) f (n + 1) =
      p.act n a (p.ringAction x f n) := by
  rw [map_mul, ringAction_symbol]
  rfl

end SymbolOperators

end AlgebraicGeometry.RingMilnor
