/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveChow

/-! # Recovery of the original henselian class group on a curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsIntegral X] (m : CurveModel X)

theorem curveEquiv_henselian_mem (a : HenselianClasses p) :
    curveEquiv p m (henselianInclusion p a) ∈ m.henselian := by
  let q := QuotientAddGroup.mk' m.henselian
  let g := (curveEquiv p m).toAddEquiv.toAddMonoidHom.comp (henselianInclusion p)
  have he : q.comp g = 0 := by
    refine Presentation.hom_ext (henselianBranch p) (centre p)
      (B := m.Group ⧸ m.henselian) (φ := q.comp g) (ψ := 0) ?_ ?_
    · intro d
      change q (curveEquiv p m (henselianInclusion p (henselianCycles p d))) = 0
      rw [henselianInclusion_cycles, curveEquiv_cycles]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (m.cycles_mem_henselian d)
    intro C x
    change q (curveEquiv p m (henselianInclusion p (henselianCurve p C x))) = 0
    rw [henselianInclusion_curve, curveEquiv_fromCurve]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (C.model.finitePush_mem_henselian m C.inclusion x)
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he a)

/-- In dimension one the higher-dimensional presentation is precisely
the class group of the chosen henselian curve model. -/
def henselianCurveEquiv : HenselianClasses p ≃ₜ+ m.henselian := by
  have h := fromTest_eq_comp p m (𝟙 X)
  let C := h.choose
  let f : X ⟶ C.normalized := h.choose_spec.choose
  have : IsFinite f := h.choose_spec.choose_spec.choose
  have he : fromTest p m (𝟙 X) = (fromCurve p C).comp (m.finitePush C.model f) :=
    h.choose_spec.choose_spec.choose_spec.2
  let g := m.henselianPush C.model f
  let e : HenselianClasses p →+ m.henselian :=
    ((curveEquiv p m).toAddEquiv.toAddMonoidHom.comp (henselianInclusion p)).codRestrict _
      (curveEquiv_henselian_mem p m)
  let t := (henselianCurve p C).comp g.toAddMonoidHom
  have ht (a : m.henselian) : henselianInclusion p (t a) = (curveEquiv p m).symm a := by
    rw [curveEquiv_symm, he]
    exact henselianInclusion_curve p C (g a)
  have h₁ : Function.LeftInverse t e := by
    intro x
    apply injective_henselianInclusion p
    rw [ht]
    exact (curveEquiv p m).symm_apply_apply _
  have h₂ : Function.RightInverse t e := by
    intro x
    apply Subtype.ext
    change curveEquiv p m (henselianInclusion p (t x)) = x.val
    rw [ht, ContinuousAddEquiv.apply_symm_apply]
  exact ⟨{ e with invFun := t, left_inv := h₁, right_inv := h₂ },
    ((curveEquiv p m).continuous.comp (continuous_henselianInclusion p)).subtype_mk _,
    (continuous_henselianCurve p C).comp g.continuous⟩

@[simp]
theorem henselianCurveEquiv_val (a : HenselianClasses p) :
    (henselianCurveEquiv p m a).val = curveEquiv p m (henselianInclusion p a) := rfl

@[simp]
theorem henselianCurveEquiv_symm (a : m.henselian) :
    henselianInclusion p ((henselianCurveEquiv p m).symm a) = fromTest p m (𝟙 X) a := by
  apply (curveEquiv p m).injective
  rw [← henselianCurveEquiv_val, ContinuousAddEquiv.apply_symm_apply, ← curveEquiv_symm,
    ContinuousAddEquiv.apply_symm_apply]

theorem henselianCurveEquiv_cycles (d : ZeroCycle X) :
    (henselianCurveEquiv p m (henselianCycles p d)).val = m.cycles d := by
  rw [henselianCurveEquiv_val, henselianInclusion_cycles, curveEquiv_cycles]

theorem henselianCurveEquiv_push {Y : Scheme.{u}} [IsIntegral Y]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (n : CurveModel Y) (f : X ⟶ Y) [IsFinite f] (a : HenselianClasses p) :
    henselianCurveEquiv q n (henselianPush p q f a) =
      m.henselianPush n f (henselianCurveEquiv p m a) := by
  apply Subtype.ext
  rw [henselianCurveEquiv_val, henselianInclusion_push]
  generalize hx : henselianCurveEquiv p m a = x
  have he : henselianInclusion p a = fromTest p m (𝟙 X) x := by
    rw [← henselianCurveEquiv_symm, ← hx, ContinuousAddEquiv.symm_apply_apply]
  rw [he, push_fromTest]
  simp only [Category.id_comp]
  change curveEquiv q n (fromTest q m f x) = m.finitePush n f x
  apply (curveEquiv q n).symm.injective
  rw [ContinuousAddEquiv.symm_apply_apply, curveEquiv_symm, ← AddMonoidHom.comp_apply,
    ← fromTest_comp q n (𝟙 Y) m f]
  simp only [Category.comp_id]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
