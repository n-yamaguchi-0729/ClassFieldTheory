/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftScale

/-! # Correcting the order of a rational function at a chosen branch

At a prime where `b` is a uniformizer and `g` a unit the function
`b / (b + g^m)` is a uniformizer. It is principal at every point
where `b` is a unit and `g` belongs to the prescribed ideal.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

variable {R F : Type u} [CommRing R] [Field F] [Algebra R F] [IsLocalRing R]
    {b d g : Fˣ}

local notation "ι" => algebraMap R F
local notation "U" => principal F (⊤ : Ideal R)

theorem unit_add_of_mem_maximal {a c : R} (ha : IsUnit a) (hc : c ∈ maximalIdeal R) :
    IsUnit (a + c) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_add, (residue_eq_zero_iff _).mpr hc, add_zero]
  exact (residue_ne_zero_iff_isUnit _).mpr ha

theorem exists_regular_sum {t : R} (ht : ¬ IsUnit t) (eb : (b : F) = ι t)
    (hg : g ∈ U) (m : ℕ) :
    ∃ d ∈ U, (d : F) = (b : F) + (g : F) ^ m := by
  obtain ⟨z, _, ez⟩ := (mem_principal _ _ _).mp hg
  have hu : IsUnit (t + (z : R) ^ m) :=
    (add_comm t ((z : R) ^ m)).symm ▸ unit_add_of_mem_maximal (z.isUnit.pow m) ht
  refine ⟨unitInField R F hu.unit,
    (mem_principal _ _ _).mpr ⟨hu.unit, Submodule.mem_top, rfl⟩, ?_⟩
  change ι (t + (z : R) ^ m) = _
  rw [map_add, map_pow, ez, eb]

theorem principal_ratio_of_sum (I : Ideal R) (hi : I ≠ ⊤)
    (hb : b ∈ U) {c : R} (hc : c ∈ I) (hd : (d : F) = (b : F) + ι c) :
    b / d ∈ principal F I := by
  obtain ⟨a, _, ea⟩ := (mem_principal _ _ _).mp hb
  have hu := unit_add_of_mem_maximal a.isUnit (le_maximalIdeal hi hc)
  let v := hu.unit
  have he : ι v = d := by
    change ι ((a : R) + c) = _
    rw [map_add, ea, hd]
  refine (mem_principal _ _ _).mpr ⟨a * v⁻¹, ?_, ?_⟩
  · have h : (a : R) - (v : R) = -c := sub_add_cancel_left _ _
    have h' := I.mul_mem_right (↑v⁻¹ : R) (h.symm ▸ I.neg_mem hc)
    rwa [sub_mul, Units.mul_inv] at h'
  · rw [Units.val_div_eq_div_val, eq_div_iff d.ne_zero, ← he, ← map_mul, Units.val_mul,
      mul_assoc, Units.inv_mul, mul_one, ea]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]

omit [IsLocalRing R] in
theorem exists_div_zpow_regular {t : R} (ht : Irreducible t) (eb : (b : F) = ι t)
    (hd : d ∈ U) (u : Fˣ) : ∃ n : ℤ, u / (b / d) ^ n ∈ U := by
  obtain ⟨⟨z, n⟩, hz⟩ := assemble_surjective F ht u
  have e : unitInField R F z * b ^ n.toAdd = u := by
    rw [show b = uniformizer F ht from Units.ext eb]
    exact hz
  refine ⟨n.toAdd, ?_⟩
  rw [← e, div_zpow, mul_div_assoc, div_div_cancel]
  exact Subgroup.mul_mem _ ((mem_principal _ _ _).mpr ⟨z, Submodule.mem_top, rfl⟩)
    (Subgroup.zpow_mem _ hd _)

end AlgebraicGeometry.RingMilnor.DVR
