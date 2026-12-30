/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorDVRIntegral
public import Mathlib.Algebra.Exact.Basic

/-! # Exactness at the fraction field in the Milnor residue sequence

In every positive degree the tame residue identifies the quotient by
the image of integral classes with the Milnor group of the residue field.
The residue field is arbitrary.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open IsDiscreteValuationRing IsLocalRing DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hπ : Irreducible π) {n : ℕ}

local notation "M" => RingMilnor.map (algebraMap R F)
local notation "P" => uniformizer F hπ

/-- Every class over the fraction field is a sum of an integral class and
a uniformizer times an integral class. -/
theorem exists_map_add_prepend_uniformizer (x : K F (n + 1)) :
    ∃ a : K R (n + 1), ∃ b : K R n, M (n + 1) a + prepend P (M n b) = x := by
  let H := (M (n + 1)).range ⊔ ((prepend P).comp (M n)).range
  have he : QuotientAddGroup.mk' H = 0 := by
    apply hom_ext_units_uniformizer F hπ
    · intro a
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact AddSubgroup.mem_sup_left ⟨symbol a, map_symbol _ _⟩
    · intro b
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact AddSubgroup.mem_sup_right ⟨symbol b, congrArg (prepend P) (map_symbol _ _)⟩
  have hx : x ∈ H := (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he x)
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨a, b, h⟩

variable (R)

/-- Exactness at the Milnor group of the fraction field. -/
theorem tameResidue_ker (n : ℕ) : (tameResidue R F n).ker = (M (n + 1)).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨π, hπ⟩ := exists_irreducible R
    obtain ⟨a, b, rfl⟩ := exists_map_add_prepend_uniformizer F hπ x
    rw [AddMonoidHom.mem_ker, map_add, tameResidue_map, zero_add,
      tameResidue_uniformizer_map] at hx
    exact (M (n + 1)).range.add_mem ⟨a, rfl⟩ (prepend_map_mem_range_of_reduction_zero F hπ b hx)
  · rintro _ ⟨x, rfl⟩
    exact tameResidue_map R F x

theorem exact_tameResidue (n : ℕ) : Function.Exact (M (n + 1)) (tameResidue R F n) := by
  intro x
  change x ∈ (tameResidue R F n).ker ↔ x ∈ (M (n + 1)).range
  rw [tameResidue_ker]

/-- The residue is an isomorphism on the quotient by the image of integral classes. -/
def tameResidueEquiv (n : ℕ) :
    (K F (n + 1) ⧸ (M (n + 1)).range) ≃+ K (ResidueField R) n :=
  (QuotientAddGroup.quotientAddEquivOfEq (tameResidue_ker R F n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (tameResidue R F n)
      (tameResidue_surjective R F n))

theorem tameResidueEquiv_mk (x : K F (n + 1)) :
    tameResidueEquiv R F n (QuotientAddGroup.mk x) = tameResidue R F n x := rfl

variable {R}

/-- Any lift of a class in the residue field gives the same inverse image
after multiplication by a uniformizer and passage to the quotient. -/
theorem tameResidueEquiv_symm_map (a : K R n) :
    (tameResidueEquiv R F n).symm (map (residue R) n a) =
      QuotientAddGroup.mk (prepend P (M n a)) :=
  (tameResidueEquiv R F n).symm_apply_eq.mpr (tameResidue_uniformizer_map F hπ a).symm

end AlgebraicGeometry.RingMilnor
