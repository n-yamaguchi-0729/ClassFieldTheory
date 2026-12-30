/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorDVRLeading
public import Nyll.SchemeTheory.Nisnevich.MilnorPrepend

/-! # Generators for the Milnor group of the fraction field of a DVR

Two additive maps agree as soon as they agree on integral unit symbols
and on symbols beginning with the uniformizer followed by integral units.
This gives uniqueness of the residue without a choice of coordinates.
-/

public section

universe u v w

namespace AlgebraicGeometry.RingMilnor.DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {π : R} (hπ : Irreducible π)
    {A : Type w} [AddCommGroup A] {n : ℕ}

local notation "U" => unitInField R F
local notation "P" => uniformizer F hπ

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F] in
theorem prepend_unit_symbol (u : Rˣ) (a : Fin n → Rˣ) :
    prepend (U u) (symbol (U ∘ a)) = symbol (U ∘ Fin.cons u a) := by
  rw [prepend_symbol, Fin.comp_cons]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem prepend_twice (a : Fin n → Rˣ) :
    prepend P (prepend P (symbol (U ∘ a))) =
      -prepend P (symbol (U ∘ Fin.cons (-1) a)) := by
  have h := prepend_neg_self P (symbol (U ∘ a))
  have he : -P = U (-1) * P := by
    rw [show U (-1) = -1 from Units.map_neg_one (algebraMap R F), neg_one_mul]
  rw [he, prepend_mul, map_add, prepend_unit_symbol] at h
  exact eq_neg_of_add_eq_zero_right h

variable {f g : K F (n + 1) →+ A}
    (hu : ∀ a : Fin (n + 1) → Rˣ,
      f (symbol (unitInField R F ∘ a)) = g (symbol (unitInField R F ∘ a)))
    (hp : ∀ a : Fin n → Rˣ,
      f (prepend (uniformizer F hπ) (symbol (unitInField R F ∘ a))) =
        g (prepend (uniformizer F hπ) (symbol (unitInField R F ∘ a))))

include hu hp

/-- The first position can be an arbitrary fraction when all others are units. -/
theorem hom_eq_prepend_units (x : Fˣ) (a : Fin n → Rˣ) :
    f (prepend x (symbol (U ∘ a))) = g (prepend x (symbol (U ∘ a))) := by
  rw [← unitPart_mul_pow F hπ x, prepend_mul, prepend_zpow, prepend_unit_symbol,
    map_add, map_add, map_zsmul, map_zsmul, hu, hp]

/-- Generation by unit symbols and symbols with exactly one uniformizer
in the first position, in every positive degree. -/
theorem hom_ext_units_uniformizer : f = g := by
  induction n with
  | zero =>
    apply RingMilnor.hom_ext
    intro a
    have he : Fin.tail a = U ∘ (fun _ => (1 : Rˣ)) := funext fun i => Fin.elim0 i
    rw [← Fin.cons_self_tail a, ← prepend_symbol, he]
    exact hom_eq_prepend_units F hπ hu hp _ _
  | succ n ih =>
    apply RingMilnor.hom_ext
    intro a
    let x := a 0
    rw [← Fin.cons_self_tail a, ← prepend_symbol]
    have he : f.comp (prepend x) = g.comp (prepend x) := by
      apply ih
      · exact hom_eq_prepend_units F hπ hu hp x
      · intro b
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, prepend_anti x P, map_neg, map_neg]
        apply congrArg Neg.neg
        refine hom_eq_prepend_units F hπ (f := f.comp (prepend P))
          (g := g.comp (prepend P)) hp ?_ x b
        intro c
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, prepend_twice, map_neg, map_neg, hp]
    exact DFunLike.congr_fun he (symbol (Fin.tail a))

end AlgebraicGeometry.RingMilnor.DVR
