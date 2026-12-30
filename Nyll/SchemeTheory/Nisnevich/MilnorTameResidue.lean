/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorDVRParameters
public import Nyll.SchemeTheory.Nisnevich.MilnorDVRGeneration
public import Nyll.SchemeTheory.Nisnevich.MilnorTameEvaluation

/-! # The tame residue on Milnor groups in all degrees

For a discrete valuation ring we first construct a residue using a chosen
uniformizer. The values on generating symbols characterize it uniquely,
so the resulting map is independent of the uniformizer. We normalize by
putting the uniformizer in the first position.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsDiscreteValuationRing IsLocalRing DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {π ρ : R} (hπ : Irreducible π) (hρ : Irreducible ρ) {n : ℕ}

local notation "U" => unitInField R F
local notation "r" => residueUnit R

/-- The residue computed with the angular component of a chosen uniformizer. -/
def tameResidueAt (n : ℕ) : K F (n + 1) →+ K (ResidueField R) n :=
  (parameters F hπ).residue n

theorem tameResidueAt_units (a : Fin (n + 1) → Rˣ) :
    tameResidueAt F hπ n (symbol (U ∘ a)) = 0 :=
  (parameters F hπ).residue_of_units _ (fun i => ord_unit F hπ (a i))

theorem tameResidueAt_prepend (x : Fˣ) (a : Fin n → Rˣ) :
    tameResidueAt F hπ n (prepend x (symbol (U ∘ a))) =
      ord F hπ x • symbol (r ∘ a) := by
  rw [prepend_symbol, tameResidueAt,
    TameParameters.residue_cons_of_units _ _ _ (fun i => ord_unit F hπ (a i))]
  have he : (parameters F hπ).ac ∘ (U ∘ a) = r ∘ a :=
    funext fun i => angular_unit F hπ (a i)
  rw [he]
  rfl

/-- The normalization holds for every uniformizer. -/
theorem tameResidueAt_uniformizer (a : Fin n → Rˣ) :
    tameResidueAt F hπ n (prepend (uniformizer F hρ) (symbol (U ∘ a))) =
      symbol (r ∘ a) := by
  rw [tameResidueAt_prepend, ord_irreducible F hπ hρ, one_smul]

/-- Changing the angular component does not change the tame residue. -/
theorem tameResidueAt_eq (n : ℕ) : tameResidueAt F hπ n = tameResidueAt F hρ n := by
  apply hom_ext_units_uniformizer F hπ
  · intro a
    rw [tameResidueAt_units, tameResidueAt_units]
  · intro a
    rw [tameResidueAt_uniformizer, tameResidueAt_uniformizer]

variable (R)

/-- The canonical tame residue from the fraction field of a discrete
valuation ring to its residue field. -/
def tameResidue (n : ℕ) : K F (n + 1) →+ K (ResidueField R) n :=
  tameResidueAt F (exists_irreducible R).choose_spec n

theorem tameResidue_units (a : Fin (n + 1) → Rˣ) :
    tameResidue R F n (symbol (U ∘ a)) = 0 :=
  tameResidueAt_units F (exists_irreducible R).choose_spec a

variable {R}

theorem tameResidue_eq (n : ℕ) : tameResidue R F n = tameResidueAt F hπ n :=
  tameResidueAt_eq F (exists_irreducible R).choose_spec hπ n

include hπ in
/-- With one arbitrary entry and a tail of units, take the order times
the reduced tail. -/
theorem tameResidue_prepend (x : Fˣ) (a : Fin n → Rˣ) :
    tameResidue R F n (prepend x (symbol (U ∘ a))) = ord F hπ x • symbol (r ∘ a) := by
  rw [tameResidue_eq F hπ, tameResidueAt_prepend]

/-- The uniformizer followed by units gives the reduced unit symbol. -/
theorem tameResidue_uniformizer (a : Fin n → Rˣ) :
    tameResidue R F n (symbol (Fin.cons (uniformizer F hπ) (U ∘ a))) =
      symbol (r ∘ a) := by
  rw [← prepend_symbol, tameResidue_prepend F hπ, ord_uniformizer, one_smul]

/-- The two evaluation rules uniquely characterize the residue map. -/
theorem tameResidue_unique (f : K F (n + 1) →+ K (ResidueField R) n)
    (hu : ∀ a : Fin (n + 1) → Rˣ, f (symbol (U ∘ a)) = 0)
    (hp : ∀ a : Fin n → Rˣ, f (symbol (Fin.cons (uniformizer F hπ) (U ∘ a))) =
      symbol (r ∘ a)) : f = tameResidue R F n := by
  apply hom_ext_units_uniformizer F hπ
  · intro a
    rw [hu, tameResidue_units]
  · intro a
    rw [prepend_symbol, hp, tameResidue_uniformizer]

end AlgebraicGeometry.RingMilnor
