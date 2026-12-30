/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Hom.Defs

/-! # Milnor symbols on commutative rings

The construction in Stacks for fields uses a graded tensor algebra.
Here the input includes local rings and nonreduced quotients. We use
the presentation by multilinear symbols of units and Steinberg relations,
with the value on the zero ring set to zero also in degree zero, as
required by the empty scheme. -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open FreeAddCommGroup

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}

/-- Relations on degree-`n` symbols. -/
inductive Relation (R : Type u) [CommRing R] (n : ℕ) :
    FreeAddCommGroup (Fin n → Rˣ) → Prop where
  /-- A single entry is multiplicative. -/
  | mul (a : Fin n → Rˣ) (i : Fin n) (x y : Rˣ) :
      Relation R n (of (Function.update a i (x * y)) -
        (of (Function.update a i x) + of (Function.update a i y)))
  /-- Two entries in distinct positions with sum one kill the symbol. -/
  | steinberg (a : Fin n → Rˣ) (i j : Fin n) (h : i ≠ j)
      (ha : (a i : R) + (a j : R) = 1) : Relation R n (of a)
  /-- There are no nonzero symbols on the empty scheme. -/
  | empty (a : Fin n → Rˣ) (h : (0 : R) = 1) : Relation R n (of a)

/-- The subgroup of multilinearity and Steinberg relations. -/
def relations (R : Type u) [CommRing R] (n : ℕ) :
    AddSubgroup (FreeAddCommGroup (Fin n → Rˣ)) :=
  AddSubgroup.closure {z | Relation R n z}

/-- The classical (unimproved) Milnor group of a commutative ring. -/
abbrev K (R : Type u) [CommRing R] (n : ℕ) :=
  FreeAddCommGroup (Fin n → Rˣ) ⧸ relations R n

/-- The class of an ordered tuple of units. -/
def symbol (a : Fin n → Rˣ) : K R n := QuotientAddGroup.mk' _ (of a)

theorem symbol_mul (a : Fin n → Rˣ) (i : Fin n) (x y : Rˣ) :
    symbol (Function.update a i (x * y)) =
      symbol (Function.update a i x) + symbol (Function.update a i y) := by
  apply sub_eq_zero.mp
  unfold symbol
  rw [← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Relation.mul a i x y))

theorem symbol_steinberg (a : Fin n → Rˣ) (i j : Fin n) (h : i ≠ j)
    (ha : (a i : R) + (a j : R) = 1) : symbol a = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Relation.steinberg a i j h ha))

theorem symbol_empty (a : Fin n → Rˣ) (h : (0 : R) = 1) : symbol a = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Relation.empty a h))

variable {A : Type v} [AddCommGroup A]

/-- Construct a homomorphism out of the ring Milnor group by prescribing
the values of symbols. -/
def descend (f : (Fin n → Rˣ) → A)
    (hm : ∀ a i x y, f (Function.update a i (x * y)) =
      f (Function.update a i x) + f (Function.update a i y))
    (hs : ∀ a i j, i ≠ j → (a i : R) + (a j : R) = 1 → f a = 0)
    (he : ∀ a, (0 : R) = 1 → f a = 0) : K R n →+ A :=
  QuotientAddGroup.lift _ (lift f) <| by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    cases hz with
    | mul a i x y =>
      rw [map_sub, map_add, lift_apply_of, lift_apply_of, lift_apply_of, hm, sub_self]
    | steinberg a i j hij ha => exact (lift_apply_of f _).trans (hs a i j hij ha)
    | empty a h => exact (lift_apply_of f _).trans (he a h)

theorem descend_symbol (f : (Fin n → Rˣ) → A) (hm hs he) (a : Fin n → Rˣ) :
    descend f hm hs he (symbol a) = f a := lift_apply_of _ _

theorem hom_ext {f g : K R n →+ A} (h : ∀ a, f (symbol a) = g (symbol a)) : f = g := by
  let q := QuotientAddGroup.mk' (relations R n)
  have eq : f.comp q = g.comp q := FreeAddCommGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (relations R n) x
  exact DFunLike.congr_fun eq y

end AlgebraicGeometry.RingMilnor
