/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameOperators

/-! # Evaluation rules for the tame residue of a tuple -/

public section

universe u v

namespace AlgebraicGeometry.RingMilnor.TameParameters

variable {F : Type u} {k : Type v} [Field F] [Field k] (p : TameParameters F k)
    {n : ℕ}

theorem value_fst (a : Fin n → Fˣ) :
    (p.operators.value (initial k) n a).1 = symbol (p.ac ∘ a) := by
  induction n with
  | zero =>
    change symbol (fun _ => (1 : kˣ)) = _
    exact congrArg symbol (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [SymbolOperators.value]
    change prepend (p.ac (a 0)) (p.operators.value (initial k) n (Fin.tail a)).1 = _
    rw [ih, prepend_symbol]
    exact congrArg symbol (Fin.cons_self_tail (p.ac ∘ a))

theorem specialize_symbol (a : Fin n → Fˣ) :
    p.specialize n (symbol a) = symbol (p.ac ∘ a) := by
  change (p.operators.evaluate (initial k) n (symbol a)).1 = _
  rw [SymbolOperators.evaluate_symbol, value_fst]

theorem residue_symbol (a : Fin (n + 1) → Fˣ) :
    p.residue n (symbol a) =
      p.ord (a 0) • symbol (p.ac ∘ Fin.tail a) -
        raise (p.signed (a 0)) n (p.operators.value (initial k) n (Fin.tail a)).2 := by
  change (p.operators.evaluate (initial k) (n + 1) (symbol a)).2 = _
  rw [SymbolOperators.evaluate_symbol, SymbolOperators.value, ← p.value_fst]
  rfl

theorem value_snd_of_units (a : Fin n → Fˣ) (ha : ∀ i, p.ord (a i) = 0) :
    (p.operators.value (initial k) n a).2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SymbolOperators.value]
    change p.ord (a 0) • (p.operators.value (initial k) n (Fin.tail a)).1 -
      raise (p.signed (a 0)) n (p.operators.value (initial k) n (Fin.tail a)).2 = 0
    rw [ha, zero_smul, ih (Fin.tail a) (fun i => ha i.succ), map_zero, sub_zero]

/-- All arguments of order zero give zero residue. -/
theorem residue_of_units (a : Fin (n + 1) → Fˣ) (ha : ∀ i, p.ord (a i) = 0) :
    p.residue n (symbol a) = 0 := by
  change (p.operators.evaluate (initial k) (n + 1) (symbol a)).2 = _
  rw [SymbolOperators.evaluate_symbol, p.value_snd_of_units _ ha]

/-- When the tail consists of units, the order of the first argument
multiplies the reduced tail symbol. -/
theorem residue_cons_of_units (x : Fˣ) (a : Fin n → Fˣ) (ha : ∀ i, p.ord (a i) = 0) :
    p.residue n (symbol (Fin.cons x a)) = p.ord x • symbol (p.ac ∘ a) := by
  rw [residue_symbol, Fin.cons_zero, Fin.tail_cons,
    p.value_snd_of_units _ ha, map_zero, sub_zero]

/-- The recursive identity in positive target degree. -/
theorem residue_cons (x : Fˣ) (a : Fin (n + 1) → Fˣ) :
    p.residue (n + 1) (symbol (Fin.cons x a)) =
      p.ord x • symbol (p.ac ∘ a) - prepend (p.signed x) (p.residue n (symbol a)) := by
  rw [residue_symbol, Fin.cons_zero, Fin.tail_cons]
  change _ = _ - prepend (p.signed x) (p.operators.evaluate (initial k) (n + 1) (symbol a)).2
  rw [SymbolOperators.evaluate_symbol]
  rfl

end AlgebraicGeometry.RingMilnor.TameParameters
