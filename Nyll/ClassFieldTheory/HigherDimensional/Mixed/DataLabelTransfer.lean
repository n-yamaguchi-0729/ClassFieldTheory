/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ConstantWild
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalModel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataRadicalFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnitMap

/-! # Transport of unramified labels across constant fields and curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral

variable {k l : Type u} [Field k] [Field l] [Finite k] [Finite l] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

/-- The covering datum on a curve admits a label unramified at infinity. -/
def UnramifiedLabel (D : SplittingRule X) : Prop :=
  ∃ L : CurveLabel c D, curveUnits c ≤ L.label.ker

theorem UnramifiedLabel.pull {d : Y ⟶ Spec (.of k)} [IsCurve k d]
    [SmoothOfRelativeDimension 1 d] {D : SplittingRule Y} (h : UnramifiedLabel d D)
    (i : X ⟶ Y) [LocallyOfFiniteType i] (hi : i ≫ d = c) : UnramifiedLabel c (D.pull i) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.pull c i hi, fun _ ha => hL (curveUnits_le_comap_curvePush c d i hi ha)⟩

variable (d : X ⟶ Spec (.of l)) [IsCurve l d] [SmoothOfRelativeDimension 1 d]

private theorem compare_units (m : CurveModel X) (x : CurveClasses c) :
    (m.geometricEquiv d).symm (m.geometricEquiv c x) ∈ curveUnits d ↔ x ∈ curveUnits c := by
  have hv {F : Type u} [Field F] [Finite F] (f : X ⟶ Spec (.of F)) :
      let b := specULiftZIsTerminal.from (Spec (.of F))
      b (genericPoint _) = specULiftZIsTerminal.from X (genericPoint X) := by
    intro b
    rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from X) (f ≫ b),
      Scheme.Hom.comp_apply]
    exact congrArg b (Subsingleton.elim _ _)
  cases m with
  | horizontal K j =>
    exfalso
    apply horizontal_base K j
    rw [← hv c]
    let b := specULiftZIsTerminal.from (Spec (.of k))
    have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
    have := Scheme.Hom.arithmetic_jacobson (𝟙 (Spec (.of (ULift.{u} ℤ))))
    exact b.closedPoints_subset_preimage_closedPoints (isClosed_discrete _)
  | vertical v e =>
    let m := CurveModel.vertical v e
    have hm {F : Type u} [Field F] [Finite F] (f : X ⟶ Spec (.of F))
        [IsCurve F f] [SmoothOfRelativeDimension 1 f] (a : CurveClasses f) :
        m.geometricEquiv f a ∈ curveUnits e ↔ a ∈ curveUnits f := by
      let b := specULiftZIsTerminal.from (Spec (.of F))
      have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
      obtain ⟨i, _, _⟩ := vertical_structure_of_generic b v ((hv f).trans (vertical_base v e _))
      have he : f ≫ i = e :=
        (cancel_mono (primeMap v)).mp (specULiftZIsTerminal.hom_ext _ _)
      exact constantEquiv_mem_curveUnits f e i he (m.geometricEquiv f) (m.geometricEquiv_cycles f) a
    exact (hm d _).symm.trans (by rw [(m.geometricEquiv d).apply_symm_apply]; exact hm c x)

theorem UnramifiedLabel.change {D : SplittingRule X} (h : UnramifiedLabel d D) :
    UnramifiedLabel c D := by
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := IsNormalIntegral.isNormal X
  obtain ⟨m⟩ := exists_curveModel (c ≫ b) (IsCurve.topologicalKrullDim_eq_one (f := c))
  obtain ⟨L, hL⟩ := h
  let e := (m.geometricEquiv c).trans (m.geometricEquiv d).symm
  let M : CurveLabel c D :=
    { Values := L.Values
      label := L.label.comp e.toAddEquiv.toAddMonoidHom
      continuous := L.continuous.comp e.continuous
      test := by
        intro E _ _ x n
        rw [L.test]
        have := ZeroCycle.isFinite_fieldPoint c x
        have := LocallyOfFiniteType.jacobsonSpace c
        change n • L.label (curveEquiv d (Wiesend.cycles d (ZeroCycle.fieldPoint x))) = 0 ↔
          n • L.label (e (curveEquiv c (Wiesend.cycles c (ZeroCycle.fieldPoint x)))) = 0
        rw [curveEquiv_cycles, curveEquiv_cycles]
        unfold e
        rw [ContinuousAddEquiv.trans_apply, m.geometricEquiv_cycles, m.geometricEquiv_symm_cycles] }
  exact ⟨M, fun a ha => hL ((compare_units c d m a).mpr ha)⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
