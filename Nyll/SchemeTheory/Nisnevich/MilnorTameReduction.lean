/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameResidue
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Reduction, multiplication by a uniformizer, and surjectivity of the residue -/

public section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsDiscreteValuationRing IsLocalRing DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Every Milnor class of the residue field is a tame residue. -/
theorem tameResidue_surjective (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (n : ℕ) : Function.Surjective (tameResidue R F n) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  have hs : Function.Surjective (residueUnit R) :=
    surjective_units_map_of_local_ringHom (residue R) residue_surjective inferInstance
  have he : QuotientAddGroup.mk' (tameResidue R F n).range = 0 := by
    apply hom_ext
    intro a
    choose b hb using fun i => hs (a i)
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨symbol (Fin.cons (uniformizer F hπ) (unitInField R F ∘ b)), ?_⟩
    rw [tameResidue_uniformizer, show residueUnit R ∘ b = a from funext hb]
  intro x
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he x)

variable (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

/-- The Milnor group of the integral ring maps into the kernel. -/
theorem tameResidue_comp_map (n : ℕ) :
    (tameResidue R F n).comp (map (algebraMap R F) (n + 1)) = 0 := by
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, map_symbol, AddMonoidHom.zero_apply]
  exact tameResidue_units R F a

theorem tameResidue_map {n : ℕ} (x : K R (n + 1)) :
    tameResidue R F n (map (algebraMap R F) (n + 1) x) = 0 :=
  DFunLike.congr_fun (tameResidue_comp_map R F n) x

variable {R} {π : R} (hπ : Irreducible π)

/-- Multiplying the image of an integral class by a uniformizer before
taking the residue is exactly reduction of that class. -/
theorem tameResidue_uniformizer_comp_map (n : ℕ) :
    (tameResidue R F n).comp
      ((prepend (uniformizer F hπ)).comp (map (algebraMap R F) n)) = map (residue R) n := by
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_symbol, map_symbol, prepend_symbol]
  exact tameResidue_uniformizer F hπ a

theorem tameResidue_uniformizer_map {n : ℕ} (x : K R n) :
    tameResidue R F n (prepend (uniformizer F hπ) (map (algebraMap R F) n x)) =
      map (residue R) n x :=
  DFunLike.congr_fun (tameResidue_uniformizer_comp_map F hπ n) x

end AlgebraicGeometry.RingMilnor
