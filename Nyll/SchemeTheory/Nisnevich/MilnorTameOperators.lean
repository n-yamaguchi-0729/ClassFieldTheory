/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorAngular
public import Nyll.SchemeTheory.Nisnevich.MilnorOperators

/-! # Simultaneous construction of specialization and tame residue

To prepend an element of order m, multiply the specialization by its
angular component. The new residue is m times the old specialization
minus the old residue multiplied by the signed angular component.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.TameParameters

variable {F : Type u} {k : Type v} [Field F] [Field k] (p : TameParameters F k)

/-- Specialization and residue in consecutive degrees. In degree zero the
second summand is ignored. -/
abbrev Pair (k : Type v) [Field k] (n : ℕ) := K k n × K k (n - 1)

/-- Prepending an entry to a residue. In degree zero there is no residue. -/
def raise (x : kˣ) : (n : ℕ) → K k (n - 1) →+ K k n
  | 0 => 0
  | _ + 1 => prepend x

theorem raise_mul (x y : kˣ) (n : ℕ) (b : K k (n - 1)) :
    raise (x * y) n b = raise x n b + raise y n b := by
  cases n with
  | zero => exact (zero_add _).symm
  | succ n => exact prepend_mul _ _ _

/-- Operation of a one-symbol on the pair of specialization and residue. -/
def action (n : ℕ) (a : Fˣ) : Pair k n →+ Pair k (n + 1) where
  toFun b := (prepend (p.ac a) b.1,
    p.ord a • b.1 - raise (p.signed a) n b.2)
  map_zero' := Prod.ext (map_zero _) (by
    change p.ord a • (0 : K k n) - raise (p.signed a) n 0 = 0
    rw [smul_zero, map_zero, sub_zero])
  map_add' x y := Prod.ext (map_add _ _ _) (by
    change p.ord a • (x.1 + y.1) - raise (p.signed a) n (x.2 + y.2) =
      (p.ord a • x.1 - raise (p.signed a) n x.2) +
      (p.ord a • y.1 - raise (p.signed a) n y.2)
    rw [smul_add, map_add, add_sub_add_comm])

theorem action_mul (n : ℕ) (a b : Fˣ) (x : Pair k n) :
    p.action n (a * b) x = p.action n a x + p.action n b x := by
  apply Prod.ext
  · change prepend (p.ac (a * b)) x.1 = prepend (p.ac a) x.1 + prepend (p.ac b) x.1
    rw [map_mul, prepend_mul]
  · change p.ord (a * b) • x.1 - raise (p.signed (a * b)) n x.2 =
      (p.ord a • x.1 - raise (p.signed a) n x.2) +
      (p.ord b • x.1 - raise (p.signed b) n x.2)
    rw [p.ord_mul, add_smul, map_mul, raise_mul, add_sub_add_comm]

theorem action_steinberg (n : ℕ) (a b : Fˣ) (h : (a : F) + (b : F) = 1) (x : Pair k n) :
    p.action (n + 1) a (p.action n b x) = 0 := by
  have hs : prepend (p.signed a) (raise (p.signed b) n x.2) = 0 := by
    cases n with
    | zero => exact map_zero _
    | succ n => exact p.signed_pair a b h _
  refine Prod.ext (p.ac_pair a b h x.1) ?_
  change p.ord a • prepend (p.ac b) x.1 -
    prepend (p.signed a) (p.ord b • x.1 - raise (p.signed b) n x.2) = 0
  rw [map_sub, map_zsmul, hs, sub_zero, p.cross_pair a b h, sub_self]

/-- The operator representation on pairs. -/
def operators : SymbolOperators F (Pair k) where
  act := p.action
  mul := p.action_mul
  steinberg := p.action_steinberg

/-- Before encountering any arguments, the empty symbol specializes to the
empty symbol and has zero residue. -/
def initial (k : Type v) [Field k] : Pair k 0 := (symbol (fun _ => 1), 0)

/-- Specialization with respect to the chosen angular component. -/
def specialize (n : ℕ) : K F n →+ K k n :=
  (AddMonoidHom.fst _ _).comp (p.operators.evaluate (initial k) n)

/-- The residue associated with the order and leading coefficients. -/
def residue (n : ℕ) : K F (n + 1) →+ K k n :=
  (AddMonoidHom.snd _ _).comp (p.operators.evaluate (initial k) (n + 1))

end AlgebraicGeometry.RingMilnor.TameParameters
