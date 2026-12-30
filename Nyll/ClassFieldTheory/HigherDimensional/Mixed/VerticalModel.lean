/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ConstantField
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldPoint

/-! # Comparing a vertical curve model with an arbitrary finite field structure -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {T : Scheme.{u}} [IsIntegral T]
    (m : CurveModel T) (c : T ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

namespace CurveModel

theorem exists_geometricEquiv :
    ∃ e : CurveClasses c ≃ₜ+ m.Group, ∀ a, e (curveCycles c a) = m.cycles a := by
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  have hb : b (genericPoint _) = specULiftZIsTerminal.from T (genericPoint T) := by
    rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from T) (c ≫ b),
      Scheme.Hom.comp_apply]
    exact congrArg b (Subsingleton.elim _ _)
  cases m with
  | horizontal K j =>
    exfalso
    apply horizontal_base K j
    rw [← hb]
    have := Scheme.Hom.arithmetic_jacobson (𝟙 (Spec (.of (ULift.{u} ℤ))))
    exact b.closedPoints_subset_preimage_closedPoints (isClosed_discrete _)
  | vertical v d =>
    obtain ⟨i, _, _⟩ := vertical_structure_of_generic b v (hb.trans (vertical_base v d _))
    have he : c ≫ i = d :=
      (cancel_mono (primeMap v)).mp (specULiftZIsTerminal.hom_ext _ _)
    exact exists_constantEquiv c d i he

/-- Change the finite field of definition without changing the divisors
or the topology. -/
def geometricEquiv : CurveClasses c ≃ₜ+ m.Group := (m.exists_geometricEquiv c).choose

@[simp]
theorem geometricEquiv_cycles (a : ZeroCycle T) :
    m.geometricEquiv c (curveCycles c a) = m.cycles a :=
  (m.exists_geometricEquiv c).choose_spec a

@[simp]
theorem geometricEquiv_symm_cycles (a : ZeroCycle T) :
    (m.geometricEquiv c).symm (m.cycles a) = curveCycles c a :=
  (m.geometricEquiv c).symm_apply_eq.mpr (m.geometricEquiv_cycles c a).symm

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
