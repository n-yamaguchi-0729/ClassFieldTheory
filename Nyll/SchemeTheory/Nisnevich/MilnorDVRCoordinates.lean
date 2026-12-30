/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Coordinates relative to a uniformizer of a discrete valuation ring

We split the nonzero fractions into their unit parts and integer orders.
Clearing a common denominator in these coordinates will also give the
leading-coefficient identity for pairs of fractions summing to one.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.DVR

open IsDiscreteValuationRing IsLocalRing

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Inclusion of integral units in the multiplicative group of fractions. -/
def unitInField : Rˣ →* Fˣ := Units.map (algebraMap R F).toMonoidHom

/-- Reduction of integral units to the residue field. -/
def residueUnit : Rˣ →* (ResidueField R)ˣ := Units.map (residue R).toMonoidHom

variable {R} {π : R} (hπ : Irreducible π)

/-- The chosen uniformizer as a nonzero fraction. -/
def uniformizer : Fˣ :=
  Units.mk0 (algebraMap R F π)
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hπ.ne_zero)

/-- Multiply a unit by the indicated integer power of the uniformizer. -/
def assemble : Rˣ × Multiplicative ℤ →* Fˣ where
  toFun a := unitInField R F a.1 * uniformizer F hπ ^ a.2.toAdd
  map_one' := by
    change unitInField R F 1 * uniformizer F hπ ^ (0 : ℤ) = 1
    rw [map_one, zpow_zero, mul_one]
  map_mul' a b := by
    change unitInField R F (a.1 * b.1) * uniformizer F hπ ^ (a.2.toAdd + b.2.toAdd) = _
    rw [map_mul, zpow_add, mul_mul_mul_comm]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem assemble_clear (u : Rˣ) (m t : ℤ) (h : 0 ≤ m + t) :
    (assemble F hπ (u, Multiplicative.ofAdd m) : F) * algebraMap R F π ^ t =
      algebraMap R F ((u : R) * π ^ (m + t).toNat) := by
  have hn : algebraMap R F π ≠ 0 := (uniformizer F hπ).ne_zero
  change ((unitInField R F u * uniformizer F hπ ^ m : Fˣ) : F) * _ = _
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
  change algebraMap R F (u : R) * algebraMap R F π ^ m * _ = _
  rw [mul_assoc, ← zpow_add₀ hn, map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg h]

theorem assemble_injective : Function.Injective (assemble F hπ) := by
  rintro ⟨u, m⟩ ⟨v, n⟩ he
  let t := max (-m.toAdd) (-n.toAdd)
  have hm : 0 ≤ m.toAdd + t := by unfold t; omega
  have hn : 0 ≤ n.toAdd + t := by unfold t; omega
  have h : (u : R) * π ^ (m.toAdd + t).toNat = (v : R) * π ^ (n.toAdd + t).toNat := by
    apply IsFractionRing.injective R F
    rw [← assemble_clear F hπ u _ t hm, ← assemble_clear F hπ v _ t hn]
    exact congrArg (fun x : Fˣ => (x : F) * algebraMap R F π ^ t) he
  refine Prod.ext (unit_mul_pow_congr_unit hπ _ _ _ _ h) ?_
  have he' := unit_mul_pow_congr_pow hπ hπ _ _ _ _ h
  apply Multiplicative.toAdd.injective
  change m.toAdd = n.toAdd
  omega

theorem assemble_surjective : Function.Surjective (assemble F hπ) := by
  intro x
  obtain ⟨n, u, hu⟩ := exists_units_eq_smul_zpow_of_irreducible hπ x.ne_zero
  refine ⟨(u, Multiplicative.ofAdd n), Units.ext ?_⟩
  change ((unitInField R F u * uniformizer F hπ ^ n : Fˣ) : F) = (x : F)
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hu, Units.smul_def, Algebra.smul_def]
  rfl

/-- The canonical factorization into unit part and order relative to the uniformizer. -/
def coordinates : Fˣ ≃* Rˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective (assemble F hπ)
    ⟨assemble_injective F hπ, assemble_surjective F hπ⟩).symm

theorem coordinates_assemble (u : Rˣ) (m : ℤ) :
    coordinates F hπ (unitInField R F u * uniformizer F hπ ^ m) =
      (u, Multiplicative.ofAdd m) :=
  (coordinates F hπ).apply_symm_apply (u, Multiplicative.ofAdd m)

theorem coordinates_unit (u : Rˣ) :
    coordinates F hπ (unitInField R F u) = (u, 1) := by
  have h := coordinates_assemble F hπ u 0
  rw [zpow_zero, mul_one] at h
  exact h

theorem coordinates_uniformizer :
    coordinates F hπ (uniformizer F hπ) = (1, Multiplicative.ofAdd 1) := by
  simpa only [zpow_one, map_one, one_mul] using coordinates_assemble F hπ 1 1

end AlgebraicGeometry.RingMilnor.DVR
