/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferLinearization
public import Nyll.SchemeTheory.Nisnevich.MilnorTameUnit

/-!
# The residue comparison on symbols with a tail from the base

Prepending a base unit anticommutes with both sides of the comparison.
For a symbol with only the first entry outside the base, this reduces
the comparison to order in degree one and a pair with a base uniformizer
in degree two.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsDiscreteValuationRing IsLocalRing DVR Module

variable (R S F E : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field E] [Algebra R F] [Algebra S E] [IsFractionRing R F] [IsFractionRing S E]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra F E] [FiniteDimensional F E]
    [FiniteDimensional (ResidueField R) (ResidueField S)] {n : ℕ}

local notation "k" => ResidueField R
local notation "l" => ResidueField S
local notation "ι" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "U" => unitInField R F

/-- The difference between the residue of the norm and the norm of
the residue at a single extension of a discrete valuation. -/
def residueError (n : ℕ) : K E (n + 1) →+ K k n :=
  (tameResidue R F n).comp (fieldNorm F E (n + 1)) -
    (fieldNorm k l n).comp (tameResidue S E n)

theorem residueError_eq_zero_iff (x : K E (n + 1)) :
    residueError R S F E n x = 0 ↔
      tameResidue R F n (fieldNorm F E (n + 1) x) = fieldNorm k l n (tameResidue S E n x) :=
  sub_eq_zero

variable {R S F E}
    (hc : ∀ r : R, algebraMap F E (algebraMap R F r) = algebraMap S E (algebraMap R S r))
    {π : R} (hπ : Irreducible π)

local notation "δ" => residueError R S F E
local notation "P" => uniformizer F hπ

include hc

theorem residueError_unit (u : Rˣ) (x : K E (n + 1)) :
    δ (n + 1) (prepend (j (U u)) x) = -prepend (residueUnit R u) (δ n x) := by
  let v := Units.map (algebraMap R S).toMonoidHom u
  have he : j (U u) = unitInField S E v := Units.ext (hc u)
  have hr : residueUnit S v =
      Units.map (algebraMap k l).toMonoidHom (residueUnit R u) := Units.ext rfl
  rw [residueError, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    fieldNorm_prepend, tameResidue_prepend_unit, he, tameResidue_prepend_unit,
    map_neg, hr, fieldNorm_prepend, residueError, AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_sub, neg_sub, neg_sub_neg]

theorem residueError_units (h₀ : ∀ x, residueError R S F E 0 x = 0)
    (a : Eˣ) (v : Fin n → Rˣ) :
    δ n (prepend a (map (ι) n (symbol (U ∘ v)))) = 0 := by
  induction n with
  | zero => exact h₀ _
  | succ n ih =>
    rw [← Fin.cons_self_tail v, Fin.comp_cons, ← prepend_symbol, map_prepend, prepend_anti,
      map_neg, residueError_unit hc, ih, map_zero, neg_zero, neg_zero]

theorem residueError_uniformizer
    (h₁ : ∀ a : Eˣ, residueError R S F E 1
      (prepend a (map (algebraMap F E) 1 (ofUnits (Additive.ofMul (uniformizer F hπ))))) = 0)
    (a : Eˣ) (v : Fin n → Rˣ) :
    δ (n + 1) (prepend a (map (ι) (n + 1) (prepend (P) (symbol (U ∘ v))))) = 0 := by
  induction n with
  | zero =>
    have he : Fin.cons (P) (U ∘ v) = fun _ : Fin 1 => (P) := by
      funext i
      rw [Fin.eq_zero i, Fin.cons_zero]
    rw [prepend_symbol, he]
    exact h₁ a
  | succ n ih =>
    rw [← Fin.cons_self_tail v, Fin.comp_cons, ← prepend_symbol, prepend_anti (P),
      map_neg, map_neg, map_neg, map_prepend, prepend_anti a, map_neg, residueError_unit hc,
      ih, map_zero, neg_zero, neg_zero, neg_zero]

theorem residueError_linear (h₀ : ∀ x, residueError R S F E 0 x = 0)
    (h₁ : ∀ a : Eˣ, residueError R S F E 1
      (prepend a (map (algebraMap F E) 1 (ofUnits (Additive.ofMul (uniformizer F hπ))))) = 0)
    {t : E} {x : K E (n + 1)} (hx : x ∈ linearSymbols F t n) :
    δ n x = 0 := by
  refine linearSymbols_ext (δ n) 0 ?_ hx
  intro a y
  cases n with
  | zero => exact h₀ _
  | succ n =>
    have he : (δ (n + 1)).comp ((prepend a).comp (map (ι) (n + 1))) = 0 := by
      apply hom_ext_units_uniformizer F hπ
      · exact residueError_units hc h₀ a
      · exact residueError_uniformizer hc hπ h₁ a
    exact DFunLike.congr_fun he y

end AlgebraicGeometry.RingMilnor.BassTate
