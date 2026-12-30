/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSteinberg
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Evaluating Milnor symbols by operators

Multiplicativity and the adjacent Steinberg relation suffice to evaluate
arbitrary symbols over a field. In fact they imply anticommutation, so
the Steinberg relation holds in nonadjacent positions as well.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open Function

/-- A degree-raising family of additive operators satisfying the symbol relations. -/
structure SymbolOperators (F : Type u) [Field F] (G : ℕ → Type v)
    [∀ n, AddCommGroup (G n)] where
  /-- Operation of a one-symbol. -/
  act : ∀ n, Fˣ → G n →+ G (n + 1)
  /-- Multiplication in the input is addition of operators. -/
  mul : ∀ n a b x, act n (a * b) x = act n a x + act n b x
  /-- The Steinberg relation for consecutive inputs. -/
  steinberg : ∀ n (a b : Fˣ), (a : F) + (b : F) = 1 →
    ∀ x, act (n + 1) a (act n b x) = 0

namespace SymbolOperators

variable {F : Type u} [Field F] {G : ℕ → Type v} [∀ n, AddCommGroup (G n)]
    (p : SymbolOperators F G) (e : G 0)

theorem anti (n : ℕ) (a b : Fˣ) (x : G n) :
    p.act (n + 1) a (p.act n b x) = -p.act (n + 1) b (p.act n a x) :=
  anti_of_steinberg (fun c d => p.act (n + 1) c (p.act n d x))
    (fun c d t => p.mul _ c d _) (fun c d t => by rw [p.mul n d t, map_add])
    (fun c d h => p.steinberg n c d h x) a b

/-- Evaluate an ordered tuple, starting with the empty symbol at a fixed vector. -/
def value : (n : ℕ) → (Fin n → Fˣ) → G n
  | 0, _ => e
  | n + 1, a => p.act n (a 0) (value n (Fin.tail a))

theorem value_mul (n : ℕ) (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :
    p.value e n (update a i (x * y)) =
      p.value e n (update a i x) + p.value e n (update a i y) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [value, update_self, Fin.tail_update_zero, p.mul]
    | succ i =>
      simp only [value, update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ, ih, map_add]

private theorem kill (n : ℕ) (a : Fin n → Fˣ) (i : Fin n) (x : Fˣ)
    (h : (x : F) + (a i : F) = 1) : p.act n x (p.value e n a) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [value]
    cases i using Fin.cases with
    | zero => exact p.steinberg n _ _ h _
    | succ i =>
      rw [p.anti, ih (Fin.tail a) i h, map_zero, neg_zero]

theorem value_steinberg (n : ℕ) (a : Fin n → Fˣ) (i j : Fin n)
    (hij : i ≠ j) (ha : (a i : F) + (a j : F) = 1) :
    p.value e n a = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [value]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact p.kill e n (Fin.tail a) j _ ha
    | succ i =>
      cases j using Fin.cases with
      | zero => exact p.kill e n (Fin.tail a) i _ ((add_comm _ _).trans ha)
      | succ j =>
        rw [ih (Fin.tail a) i j (fun h => hij (congrArg Fin.succ h)) ha, map_zero]

/-- The additive map on the Milnor group induced by the operators. -/
def evaluate (n : ℕ) : K F n →+ G n :=
  descend (p.value e n) (p.value_mul e n) (p.value_steinberg e n)
    (fun _ h => (zero_ne_one h).elim)

theorem evaluate_symbol (n : ℕ) (a : Fin n → Fˣ) :
    p.evaluate e n (symbol a) = p.value e n a :=
  descend_symbol _ _ _ _ _

end SymbolOperators

end AlgebraicGeometry.RingMilnor
