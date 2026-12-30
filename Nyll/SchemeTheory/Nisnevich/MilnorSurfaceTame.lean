/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow
public import StacksFrontier.AlgebraicGeometry.Chow.TameSymbol.Fraction
import Mathlib.Tactic.FinCases

/-! # Comparison of the two tame-symbol conventions

The residue of Milnor symbols here uses a uniformizer in the first
position. In Stacks, Tag 0EAH, the uniformizer is in the second
position. Swapping the two arguments gives the Milnor residue map.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {A : Type u} [CommRing A] [IsLocalRing A]
    {F : Type v} [Field F] [Algebra A F] [IsFractionRing A F]

/-- The additive map on Milnor K₂ defined by a Stacks tame symbol. -/
def tamePair (S : TameSymbol A F) : K F 2 →+ Additive (ResidueField A)ˣ := by
  refine descend (fun a => Additive.ofMul (S (a 1) (a 0))) ?_ ?_ (fun _ h => (zero_ne_one h).elim)
  · intro a i x y
    fin_cases i
    · change Additive.ofMul (S (a 1) (x * y)) = Additive.ofMul (S (a 1) x * S (a 1) y)
      rw [S.map_mul_right]
    · change Additive.ofMul (S (x * y) (a 0)) = Additive.ofMul (S x (a 0) * S y (a 0))
      rw [S.map_mul_left]
  · intro a i j h ha
    suffices (a 1 : F) + (a 0 : F) = 1 from congrArg Additive.ofMul (S.steinberg _ _ this)
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact (add_comm _ _).trans ha
    · exact ha
    · exact (h rfl).elim

theorem tamePair_symbol (S : TameSymbol A F) (a : Fin 2 → Fˣ) :
    tamePair S (symbol a) = Additive.ofMul (S (a 1) (a 0)) :=
  descend_symbol _ _ _ _ _

section DVR

open DVR IsDiscreteValuationRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Ring.KrullDimLE 1 R] (E : Type v) [Field E] [Algebra R E] [IsFractionRing R E]
    (S : RegularTameSymbol R)

private theorem extend_integral (u : Rˣ) (x : nonZeroDivisors R) :
    S.extend E (unitInField R E u) (regularFractionUnit x) =
      residueUnit R u ^ (Ring.ord R (x : R)).toNat := by
  let a : nonZeroDivisors R := ⟨u, mem_nonZeroDivisors_of_ne_zero u.ne_zero⟩
  have he : unitInField R E u = regularFractionUnit a :=
    Units.ext (regularFractionUnit_val a).symm
  rw [he, S.extend_regularFractionUnit, S.unit_left a x u rfl]
  rfl

theorem extend_units (u v : Rˣ) :
    S.extend E (unitInField R E u) (unitInField R E v) = 1 := by
  let x : nonZeroDivisors R := ⟨v, mem_nonZeroDivisors_of_ne_zero v.ne_zero⟩
  have he : unitInField R E v = regularFractionUnit x :=
    Units.ext (regularFractionUnit_val x).symm
  rw [he, extend_integral, show Ring.ord R (x : R) = 0 from Ring.ord_of_isUnit v.isUnit,
    ENat.toNat_zero, pow_zero]

theorem extend_uniformizer {π : R} (hπ : Irreducible π) (u : Rˣ) :
    S.extend E (unitInField R E u) (uniformizer E hπ) = residueUnit R u := by
  let x : nonZeroDivisors R := ⟨π, mem_nonZeroDivisors_of_ne_zero hπ.ne_zero⟩
  have he : uniformizer E hπ = regularFractionUnit x :=
    Units.ext (regularFractionUnit_val x).symm
  rw [he, extend_integral, show Ring.ord R (x : R) = 1 from Ring.ord_of_irreducible hπ,
    ENat.toNat_one, pow_one]

/-- In a DVR any regular tame symbol gives the canonical Milnor residue. -/
theorem tamePair_eq_residue :
    tamePair (S.extend E) = toUnits.comp (tameResidue R E 1) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  apply hom_ext_units_uniformizer E hπ
  · intro a
    rw [tamePair_symbol, AddMonoidHom.comp_apply, tameResidue_units, map_zero]
    exact congrArg Additive.ofMul (extend_units E S (a 1) (a 0))
  · intro a
    rw [prepend_symbol, tamePair_symbol, AddMonoidHom.comp_apply,
      tameResidue_uniformizer E hπ, toUnits_symbol]
    exact congrArg Additive.ofMul (extend_uniformizer E S hπ (a 0))

end DVR

end AlgebraicGeometry.RingMilnor.Surface
