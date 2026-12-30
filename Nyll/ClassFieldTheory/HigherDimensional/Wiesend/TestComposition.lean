/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCurve

/-! # Composition on smooth curves and their maps into the class group -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X Y Z T : Scheme.{u}}
    (c : Y ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Z ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (e : T ⟶ Spec (.of k)) [IsCurve k e] [SmoothOfRelativeDimension 1 e]

theorem curvePush_id :
    curvePush c c (𝟙 Y) (Category.id_comp _) = AddMonoidHom.id _ := by
  have := totallyDisconnected_curveClasses c
  have := LocallyOfFiniteType.jacobsonSpace c
  apply curve_hom_ext c (continuous_curvePush _ _ _ _) continuous_id
  intro a
  rw [curvePush_cycles, ZeroCycle.push_id]
  rfl

theorem curvePush_comp (i : Y ⟶ Z) [LocallyOfFiniteType i] (j : Z ⟶ T) [LocallyOfFiniteType j]
    (hi : i ≫ d = c) (hj : j ≫ e = d) (h : (i ≫ j) ≫ e = c) :
    curvePush c e (i ≫ j) h = (curvePush d e j hj).comp (curvePush c d i hi) := by
  have := totallyDisconnected_curveClasses e
  have := LocallyOfFiniteType.jacobsonSpace e
  have := LocallyOfFiniteType.jacobsonSpace d
  apply curve_hom_ext c (g := (curvePush d e j hj).comp (curvePush c d i hi))
    (continuous_curvePush c e (i ≫ j) h)
    ((continuous_curvePush d e j hj).comp (continuous_curvePush c d i hi))
  intro a
  rw [AddMonoidHom.comp_apply, curvePush_cycles, curvePush_cycles, curvePush_cycles,
    ZeroCycle.push_comp, AddMonoidHom.comp_apply]

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Testing with the normalization itself recovers the original summand map. -/
theorem fromTest_inclusion (C : ClosedCurve p) :
    fromTest p C.base C.inclusion C.inclusion_base = fromCurve p C := by
  apply AddMonoidHom.ext
  intro a
  rw [fromTest_factor _ _ _ _ C (𝟙 _) (Category.id_comp _) (Category.id_comp _), curvePush_id]
  rfl

/-- A finite change of test curve has the same effect before and after
passing to the normalization of the image. -/
theorem fromTest_comp (i : Y ⟶ Z) [IsFinite i] (j : Z ⟶ X) [IsFinite j]
    (hi : i ≫ d = c) (hj : j ≫ p = d) (h : (i ≫ j) ≫ p = c) :
    fromTest p c (i ≫ j) h = (fromTest p d j hj).comp (curvePush c d i hi) := by
  obtain ⟨C, f, _, hf, he, ht⟩ := fromTest_eq_comp p d j hj
  have hC : (i ≫ f) ≫ C.inclusion = i ≫ j := by rw [Category.assoc, hf]
  have hc : (i ≫ f) ≫ C.base = c := by rw [Category.assoc, he, hi]
  apply AddMonoidHom.ext
  intro a
  rw [fromTest_factor _ _ _ _ C (i ≫ f) hC hc, curvePush_comp c d C.base i f hi he hc, ht]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
