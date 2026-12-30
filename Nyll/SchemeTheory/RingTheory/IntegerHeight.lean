/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.RingTheory.Catenary.Localization
public import StacksFrontier.RingTheory.DimensionFormula.GeneratorInduction
public import StacksFrontier.RingTheory.Excellent.Basic
public import Mathlib.RingTheory.KrullDimension.PID
public import Nyll.GaloisCohomology.FieldTheory.FiniteTypeClosedResidue

/-! # Dimension at closed points of an arithmetic domain -/

public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R] [Algebra.FiniteType ℤ R] (m : Ideal R) [m.IsMaximal]

theorem under_int_ne_bot_of_finiteType : m.under ℤ ≠ ⊥ := by
  have := FieldTheory.finite_quotient_of_finiteType_int R m
  let f := (Ideal.Quotient.mk m).comp (algebraMap ℤ R)
  intro h
  have he : RingHom.ker f = ⊥ := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact h
  have : Finite ℤ := Finite.of_injective f ((RingHom.injective_iff_ker_eq_bot f).mpr he)
  exact not_finite ℤ

/-- The finite residue field contributes no transcendence degree and
the prime of the integers contributes exactly one dimension. -/
theorem height_of_finiteType_int [IsDomain R] [CharZero R] :
    m.height = (Cardinal.toNat (Algebra.trdeg ℤ R) : ℕ∞) + 1 := by
  let p := m.under ℤ
  have : p.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot inferInstance
    (under_int_ne_bot_of_finiteType m)
  have := FieldTheory.finite_quotient_of_finiteType_int R m
  have : Finite m.ResidueField := Finite.of_surjective _
    m.bijective_algebraMap_quotient_residueField.surjective
  let := Ideal.ResidueField.algebraOfLiesOver p m
  have : Module.Finite p.ResidueField m.ResidueField := Module.Finite.of_finite
  have hcat : Ring.IsUniversallyCatenary ℤ :=
    (isExcellent_of_standard_classes_and_finiteType.{0, 0}).2.2.1.2
  have hcat' : IsUniversallyCatenary ℤ := by
    intro C _ _ _
    exact Ring.isCatenary_iff_isCatenarySpace_primeSpectrum.mp (hcat C)
  have h := height_add_trdeg_residue_eq (FaithfulSMul.algebraMap_injective ℤ R) hcat' p m
  change m.height + (Cardinal.toNat (Algebra.trdeg p.ResidueField m.ResidueField) : ℕ∞) =
    p.height + _ at h
  rw [trdeg_eq_zero (R := p.ResidueField), Cardinal.zero_toNat, Nat.cast_zero, add_zero,
    IsPrincipalIdealRing.height_eq_one_of_isMaximal p Int.not_isField, add_comm] at h
  exact h

end Ideal
