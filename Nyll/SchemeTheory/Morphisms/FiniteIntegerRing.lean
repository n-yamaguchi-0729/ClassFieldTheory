/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Finiteness

/-! # A normal characteristic-zero finite integer algebra is the full ring of integers -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

namespace AlgebraicGeometry

variable (A : Type u) [CommRing A] [IsDomain A] [Module.Finite ℤ A] [CharZero A]

/-- The fraction field is finite over the rationals. -/
theorem numberField_fractionRing_of_finite_int : NumberField (FractionRing A) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    have :=
      IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℚ) (A := FractionRing A)
        (Subsingleton.elim _ _)
    exact Module.Finite.of_isLocalization ℤ A ℤ⁰

omit [IsDomain A] in
/-- Integrality over the integers can be tested inside the given normal ring. -/
theorem isIntegralClosure_of_finite_int [IsIntegrallyClosed A] :
    IsIntegralClosure A ℤ (FractionRing A) := by
  have : IsIntegralClosure A A (FractionRing A) :=
    (isIntegrallyClosed_iff_isIntegralClosure (FractionRing A)).mp inferInstance
  apply isIntegralClosure_iff.mpr
  intro x
  rw [← IsIntegralClosure.isIntegral_iff (R := A)]
  exact ⟨fun h ↦ h.tower_top, isIntegral_trans x⟩

/-- The original finite integral model is isomorphic to the number ring. -/
def finiteIntegerRingEquiv [IsIntegrallyClosed A] : A ≃+* 𝓞 (FractionRing A) :=
  have := isIntegralClosure_of_finite_int A
  (NumberField.RingOfIntegers.equiv (K := FractionRing A) A).symm

end AlgebraicGeometry
