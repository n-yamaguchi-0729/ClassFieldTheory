/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameResidue

/-! # Multiplication by a unit anticommutes with the residue -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsDiscreteValuationRing DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}

theorem tameResidue_prepend_unit (u : Rˣ) (x : K F (n + 1)) :
    tameResidue R F (n + 1) (prepend (unitInField R F u) x) =
      -prepend (residueUnit R u) (tameResidue R F n x) := by
  have h : (tameResidue R F (n + 1)).comp (prepend (unitInField R F u)) =
      -((prepend (residueUnit R u)).comp (tameResidue R F n)) := by
    obtain ⟨π, hπ⟩ := exists_irreducible R
    apply hom_ext_units_uniformizer F hπ
    · intro a
      rw [AddMonoidHom.comp_apply, prepend_unit_symbol, tameResidue_units,
        AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, tameResidue_units, map_zero, neg_zero]
    · intro a
      rw [AddMonoidHom.comp_apply, prepend_anti, map_neg, prepend_unit_symbol,
        prepend_symbol, tameResidue_uniformizer, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
        prepend_symbol, tameResidue_uniformizer, prepend_symbol, Fin.comp_cons]
  exact DFunLike.congr_fun h x

end AlgebraicGeometry.RingMilnor
