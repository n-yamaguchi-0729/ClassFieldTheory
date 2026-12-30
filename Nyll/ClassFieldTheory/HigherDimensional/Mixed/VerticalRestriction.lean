/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldPoint
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCharacter

/-! # Restriction of arithmetic characters to vertical curves -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X Y C D : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] (θ : Classes p →+ T)
    (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (i : C ⟶ X) [LocallyOfFiniteType i]

/-- Evaluate a vertical test curve in the mixed class group. Its
finite field of definition need not be the prime field. -/
def fromVerticalCurve : CurveClasses c →+ Classes p :=
  let b := specULiftZIsTerminal.from (Spec (.of k))
  let : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  (mapClasses (c ≫ b) p i).comp
    ((geometricEquiv (c ≫ b) c).symm.toAddEquiv.toAddMonoidHom.comp
      (Wiesend.curveEquiv c).symm.toAddEquiv.toAddMonoidHom)

theorem continuous_fromVerticalCurve : Continuous (fromVerticalCurve p c i) := by
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  exact (continuous_mapClasses (c ≫ b) p i).comp
    ((geometricEquiv (c ≫ b) c).symm.continuous.comp (Wiesend.curveEquiv c).symm.continuous)

theorem fromVerticalCurve_cycles (a : ZeroCycle C) :
    let := p.arithmetic_jacobson
    fromVerticalCurve p c i (curveCycles c a) = cycles p (ZeroCycle.push i a) := by
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  have := p.arithmetic_jacobson
  change mapClasses (c ≫ b) p i ((geometricEquiv (c ≫ b) c).symm
    ((Wiesend.curveEquiv c).symm _)) = _
  rw [← Wiesend.curveEquiv_cycles, ContinuousAddEquiv.symm_apply_apply,
    geometricEquiv_symm_cycles, mapClasses_cycles]

/-- Restriction to the actual idèle class group, not just its cycles. -/
def restrictCurve : CurveClasses c →+ T := θ.comp (fromVerticalCurve p c i)

theorem restrictCurve_fieldClass {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ C) :
    restrictCurve p θ c i (Wiesend.curveEquiv c (Wiesend.fieldClass c x)) =
      θ (fieldClass p (x ≫ i)) := by
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  change θ (mapClasses (c ≫ b) p i ((geometricEquiv (c ≫ b) c).symm
    ((Wiesend.curveEquiv c).symm _))) = _
  rw [ContinuousAddEquiv.symm_apply_apply, ← mapClasses_fieldClass (c ≫ b) p i]
  exact congrArg (fun a ↦ θ (mapClasses (c ≫ b) p i a)) (geometricEquiv_symm_cycles _ _ _)

variable [TopologicalSpace T] (hθ : Continuous θ)

include hθ in
theorem continuous_restrictCurve : Continuous (restrictCurve p θ c i) :=
  hθ.comp (continuous_fromVerticalCurve p c i)

variable [DiscreteTopology T]

include hθ in
theorem restrictCurve_comp (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [QuasiCompact q] [IsSeparated q] (j : Y ⟶ X) [LocallyOfFiniteType j]
    (a : C ⟶ Y) [LocallyOfFiniteType a] :
    restrictCurve q (θ.comp (mapClasses q p j)) c a = restrictCurve p θ c (a ≫ j) := by
  have := p.arithmetic_jacobson
  have := q.arithmetic_jacobson
  apply curve_hom_ext c
    (continuous_restrictCurve q _ c a (hθ.comp (continuous_mapClasses q p j)))
    (continuous_restrictCurve p θ c (a ≫ j) hθ)
  intro x
  simp only [restrictCurve, AddMonoidHom.comp_apply, fromVerticalCurve_cycles, mapClasses_cycles,
    ZeroCycle.push_comp]

include hθ in
theorem restrictCurve_curvePush
    (d : D ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (e : C ⟶ D) [LocallyOfFiniteType e] (he : e ≫ d = c)
    (a : D ⟶ X) [LocallyOfFiniteType a] :
    (restrictCurve p θ d a).comp (curvePush c d e he) = restrictCurve p θ c (e ≫ a) := by
  have := p.arithmetic_jacobson
  have := LocallyOfFiniteType.jacobsonSpace d
  refine curve_hom_ext c ?_ ?_ ?_
  · exact (continuous_restrictCurve _ _ _ _ hθ).comp (continuous_curvePush c d e he)
  · exact continuous_restrictCurve _ _ _ _ hθ
  intro b
  simp only [restrictCurve, AddMonoidHom.comp_apply, curvePush_cycles, fromVerticalCurve_cycles,
    ZeroCycle.push_comp]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
