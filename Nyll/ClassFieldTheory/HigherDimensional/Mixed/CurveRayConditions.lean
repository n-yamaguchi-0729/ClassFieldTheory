/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveIntegerConditions
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TotallyImaginary
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCongruence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayBasis

/-! # Ray conditions of prescribed depth on the normalized curves

Vertical curves use powers of the reduced divisor at infinity. Horizontal
curves use the corresponding ideal sheaves on the rings of integers. Real
places are unrestricted. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicCurve EtaleFundamentalGroups.Inertia FunctionField.RayClass KatoSaito

namespace CurveModel

variable {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T)

/-- The open subgroup at depth `n + 1` on the compactification of a curve. -/
def rayCondition (n : ℕ) : OpenAddSubgroup m.Group := by
  cases m with
  | vertical v c =>
    exact ⟨curveRayUnits c ((n + 1) • reducedBoundary c), isOpen_curveRayUnits c _⟩
  | horizontal K j =>
    exact integerPowerCondition K j.opensRange (Set.range_nonempty j) n

theorem rayCondition_antitone : Antitone m.rayCondition := by
  cases m with
  | vertical v c =>
    intro i j hij
    apply curveRayUnits_antitone c
    intro t
    rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hij)
  | horizontal K j =>
    exact integerPowerCondition_antitone K j.opensRange (Set.range_nonempty j)

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* X.functionField)

include e in
/-- The full set of ray conditions suffices when the function field
of the ambient normal scheme contains a totally imaginary number field. -/
theorem exists_rayCondition_le (f : T ⟶ X) (W : OpenAddSubgroup m.Group) :
    ∃ n, m.rayCondition n ≤ W := by
  cases m with
  | vertical v c =>
    obtain ⟨n, hn, hle⟩ := (hasBasis_curveRayUnits_nsmul c).mem_iff.mp
      (W.isOpen.mem_nhds W.zero_mem)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨i, hle⟩
  | horizontal K j =>
    have := isTotallyComplex_of_curve e f K j
    exact exists_integerPowerCondition_le K j.opensRange (Set.range_nonempty j) W

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
