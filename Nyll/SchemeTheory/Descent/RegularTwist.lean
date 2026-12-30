/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.FreeProjection
public import Nyll.SchemeTheory.Morphisms.ArithmeticRegular
import Nyll.SchemeTheory.LocalGeometry.SmoothRegularStalks

/-! # Arithmetic geometry of the invariant quotient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

namespace FreeTwist

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]
    {X Y : Scheme.{u}} {s : Y ⟶ Y} {x : Spec (.of E) ⟶ Y} (D : FreeTwist L s x)

local notation "F" => frobeniusAlgEquivOfAlgebraic E L
local notation "A" => FixedPoints.subring D.S Gal(L/E)
local notation "q" => Spec.algebraMap A D.S

/-- Regularity ascends along the smooth projection and descends
along the faithfully flat map to the invariant quotient. -/
theorem regular [IsAffine Y] (h : IsRegular Y) : IsRegular (Spec (.of A)) := by
  have := (isRegular_iff_isRegularRing_appTop Y).mp h
  have := D.smooth
  have hS : IsRegular (Spec (.of D.S)) := by
    have := (isRegular_iff_regular_stalks _).mp h |>.1
    exact (isRegular_iff_regular_stalks _).mpr
      ⟨LocallyOfFiniteType.isLocallyNoetherian D.a,
        Smooth.isRegularLocalRing_stalk_of_isRegularRing D.a⟩
  have := (isRegular_spec_iff _).mp hS
  exact (isRegular_spec_iff _).mpr D.free.regular

include D in
theorem finiteType (p : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] :
    Algebra.FiniteType ℤ D.S :=
  have := D.smooth
  (locallyOfFiniteType_integer_spec_iff (D.a ≫ p)).mp inferInstance

theorem projection_properties (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (j : Y ⟶ X) [LocallyOfFiniteType j] [IsDominant j] (i : Spec (.of A) ⟶ X)
    (hi : q ≫ i = D.a ≫ j) : LocallyOfFiniteType i ∧ IsDominant i := by
  have := D.finiteType (j ≫ p)
  have := MulSemiringAction.finiteType_invariants Gal(L/E) D.S
  have : LocallyOfFiniteType (i ≫ p) := (locallyOfFiniteType_integer_spec_iff _).mpr inferInstance
  have := D.dominant
  have : IsDominant (q ≫ i) := by rw [hi]; infer_instance
  exact ⟨locallyOfFiniteType_of_comp i p, IsDominant.of_comp q i⟩

end FreeTwist

end AlgebraicGeometry.SemilinearDescent
