/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCurveNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Pushforward

/-! # Finite pushforward in the henselian presentation -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [IsFinite f]

private theorem lift_henselian_curve (C : ClosedCurve p) :
    ∃ g : C.model.henselian →+ HenselianClasses q, Continuous g ∧ ∀ x,
      henselianInclusion q (g x) = push p q f (fromCurve p C x) := by
  obtain ⟨D, i, _, -, hi⟩ := fromTest_eq_comp q C.model (C.inclusion ≫ f)
  let h := C.model.henselianPush D.model i
  refine ⟨(henselianCurve q D).comp h.toAddMonoidHom,
    (continuous_henselianCurve q D).comp h.continuous, fun x => ?_⟩
  rw [AddMonoidHom.comp_apply, henselianInclusion_curve, push_fromCurve, hi]
  rfl

/-- The norm on the full presentation has a unique continuous
restriction to henselian classes. This statement includes all boundary
terms even for non-Hausdorff class groups. -/
theorem existsUnique_henselianPush :
    ∃! g : HenselianClasses p →+ HenselianClasses q, Continuous g ∧
      ∀ a, henselianInclusion q (g a) = push p q f (henselianInclusion p a) := by
  have := p.arithmetic_jacobson
  have := q.arithmetic_jacobson
  let d := (henselianCycles q).comp (ZeroCycle.push f)
  choose g hg he using lift_henselian_curve p q f
  have h (C : ClosedCurve p) (x : closedPoints C.normalized) :
      g C (henselianBranch p C x) = d (centre p C x) := by
    apply injective_henselianInclusion q
    rw [he, show (henselianBranch p C x).val = C.model.cycles (ZeroCycle.point x) from rfl,
      fromCurve_cycles, push_cycles, show d (centre p C x) =
        henselianCycles q (ZeroCycle.push f (centre p C x)) from rfl,
      henselianInclusion_cycles]
    rfl
  let N : HenselianClasses p →+ HenselianClasses q :=
    Presentation.lift (henselianBranch p) (centre p) d g h
  have heN : (henselianInclusion q).comp N = (push p q f).comp (henselianInclusion p) := by
    refine Presentation.hom_ext (henselianBranch p) (centre p) ?_ ?_
    · intro a
      change henselianInclusion q (N (henselianCycles p a)) =
        push p q f (henselianInclusion p (henselianCycles p a))
      have ha : N (henselianCycles p a) = d a := Presentation.lift_cycles _ _ _ _ h a
      rw [ha, henselianInclusion_cycles, push_cycles]
      exact henselianInclusion_cycles q (ZeroCycle.push f a)
    intro C a
    change henselianInclusion q (N (henselianCurve p C a)) =
      push p q f (henselianInclusion p (henselianCurve p C a))
    have ha : N (henselianCurve p C a) = g C a := Presentation.lift_curve _ _ _ _ h C a
    rw [ha, he, henselianInclusion_curve]
  refine ⟨N, ⟨Presentation.continuous_lift _ _ d g h hg, DFunLike.congr_fun heN⟩, ?_⟩
  rintro M ⟨-, hM⟩
  exact AddMonoidHom.ext fun a => injective_henselianInclusion q
    ((hM a).trans (DFunLike.congr_fun heN a).symm)

/-- Pushforward of henselian classes by a finite morphism. -/
def henselianPush : HenselianClasses p →+ HenselianClasses q :=
  (existsUnique_henselianPush p q f).choose

theorem continuous_henselianPush : Continuous (henselianPush p q f) :=
  (existsUnique_henselianPush p q f).choose_spec.1.1

@[simp]
theorem henselianInclusion_push (a : HenselianClasses p) :
    henselianInclusion q (henselianPush p q f a) = push p q f (henselianInclusion p a) :=
  (existsUnique_henselianPush p q f).choose_spec.1.2 a

theorem henselianPush_cycles (a : ZeroCycle X) :
    let := q.arithmetic_jacobson
    henselianPush p q f (henselianCycles p a) = henselianCycles q (ZeroCycle.push f a) := by
  intro
  apply injective_henselianInclusion q
  rw [henselianInclusion_push, henselianInclusion_cycles, push_cycles, henselianInclusion_cycles]

@[simp]
theorem henselianPush_id : henselianPush p p (𝟙 X) = AddMonoidHom.id _ := by
  ext a
  apply injective_henselianInclusion p
  rw [henselianInclusion_push, push_id]
  rfl

theorem henselianPush_comp (r : Z ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r]
    [QuasiCompact r] [IsSeparated r] (g : Y ⟶ Z) [IsFinite g] :
    henselianPush p r (f ≫ g) = (henselianPush q r g).comp (henselianPush p q f) := by
  ext a
  apply injective_henselianInclusion r
  rw [AddMonoidHom.comp_apply, henselianInclusion_push, henselianInclusion_push,
    henselianInclusion_push, push_comp p q f r g]
  rfl

theorem henselianReciprocity_push [IsIntegral X] [IsIntegral Y] {Ω Ω' : Type u}
    [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y) (a : HenselianClasses p) :
    abelianFundamentalGroupHom z f y (henselianReciprocity p z a).toMul =
      (henselianReciprocity q y (henselianPush p q f a)).toMul := by
  unfold henselianReciprocity
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, henselianInclusion_push]
  exact reciprocity_push p q f z y _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
