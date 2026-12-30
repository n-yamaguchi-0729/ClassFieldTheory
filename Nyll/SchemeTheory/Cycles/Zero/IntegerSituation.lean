/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat
public import Nyll.SchemeTheory.Cycles.Zero.Chow
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenaryExamples

/-! # The Stacks Chow situation over the integers -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Stacks.Chow

private theorem integer_step {x y : Spec (.of (ULift.{u} ℤ))} (h : x ⤳ y) (hne : x ≠ y) :
    ¬ IsClosed ({x} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      IsClosed ({y} : Set (Spec (.of (ULift.{u} ℤ)))) := by
  have hx : ¬ IsClosed ({x} : Set (Spec (.of (ULift.{u} ℤ)))) :=
    fun hc ↦ hne (Set.mem_singleton_iff.mp (h.mem_closed hc rfl)).symm
  refine ⟨hx, ?_⟩
  by_contra hy
  exact hne (PrimeSpectrum.ext ((arithmetic_prime_eq_bot x hx).trans
    (arithmetic_prime_eq_bot y hy).symm))

open Classical in
/-- Dimension one at the generic point and zero at every closed prime. -/
def integerDimensionFunction : DimensionFunction (Spec (.of (ULift.{u} ℤ))) where
  toFun x := if IsClosed ({x} : Set (Spec (.of (ULift.{u} ℤ)))) then 0 else 1
  strictAnti_specializes := by
    intro x y h hn
    obtain ⟨hx, hy⟩ := integer_step h hn
    simp only [hy, ↓reduceIte, hx, zero_lt_one]
  step_immediate := by
    intro x y h
    obtain ⟨hx, hy⟩ := integer_step h.1 h.2.1
    simp only [hx, ↓reduceIte, hy, zero_add]

/-- The arithmetic base for integral Chow groups with the absolute dimension grading. -/
abbrev integerChowSituation : ChowSituation.{u} where
  S := Spec (.of (ULift.{u} ℤ))
  isLocallyNoetherian := Scheme.Hom.arithmetic_locallyNoetherian (𝟙 _)
  isUniversallyCatenary := Scheme.isUniversallyCatenary_of_locallyOfFiniteType_over_int (𝟙 _)
  dimensionFunction := integerDimensionFunction

theorem integer_dimension_zero (x : integerChowSituation.{u}.S)
    (hx : IsClosed ({x} : Set integerChowSituation.S)) :
    integerChowSituation.dimensionFunction x = 0 := by
  simp only [integerChowSituation, integerDimensionFunction, hx, ↓reduceIte]

variable {X Z : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

include p in
/-- Absolute dimension one is detected by a single saturated specialization
of the generic point to a closed point, in both characteristics. -/
theorem arithmetic_dimension_one_of_immediate [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (x : closedPoints X) (h : IsImmediateSpecialization (i (genericPoint Z)) x.val) :
    topologicalKrullDim Z = 1 := by
  have := jacobsonSpace_spec_uliftInt.{u}
  let C := integerChowSituation.{u}
  obtain ⟨d, hd⟩ := relativeDimension_isDimensionFunction C.isUniversallyCatenary
    C.dimensionFunction p
  have he := d.step_immediate h
  rw [hd, hd, relativeDimension_eq_zero_of_isClosed C integer_dimension_zero p x.val x.property,
    zero_add] at he
  rw [topologicalKrullDim_eq_relativeDimension_toNat C integer_dimension_zero p i _
    (genericPoint_spec Z), he]
  simp only [Int.toNat_one, Nat.cast_one]

end Stacks.Chow
