/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TestCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Reciprocity

/-! # Norms for finite morphisms of arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [IsFinite f]

/-- All boundary values are prescribed as well as the values on
closed points, even if the target is not Hausdorff. -/
theorem existsUnique_push :
    let := q.arithmetic_jacobson
    ∃! N : Classes p →+ Classes q, Continuous N ∧
      (∀ a, N (cycles p a) = cycles q (ZeroCycle.push f a)) ∧
      (∀ C a, N (fromCurve p C a) = fromTest q C.model (C.inclusion ≫ f) a) := by
  intro jac
  have := p.arithmetic_jacobson
  apply existsUnique_lift p ((cycles q).comp (ZeroCycle.push f))
    (fun C ↦ fromTest q C.model (C.inclusion ≫ f))
    (fun C ↦ continuous_fromTest _ _ _)
  intro C x
  rw [branch, fromTest_cycles, ZeroCycle.push_comp, AddMonoidHom.comp_apply]
  rfl

/-- Finite pushforward on arithmetic classes. -/
def push : Classes p →+ Classes q := (existsUnique_push p q f).choose

theorem continuous_push : Continuous (push p q f) :=
  (existsUnique_push p q f).choose_spec.1.1

theorem push_cycles (a : ZeroCycle X) :
    let := q.arithmetic_jacobson
    push p q f (cycles p a) = cycles q (ZeroCycle.push f a) :=
  (existsUnique_push p q f).choose_spec.1.2.1 a

theorem push_fromCurve (C : ClosedCurve p) (a : C.model.Group) :
    push p q f (fromCurve p C a) = fromTest q C.model (C.inclusion ≫ f) a :=
  (existsUnique_push p q f).choose_spec.1.2.2 C a

theorem push_fromTest {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T)
    (j : T ⟶ X) [IsFinite j] (a : m.Group) :
    push p q f (fromTest p m j a) = fromTest q m (j ≫ f) a := by
  obtain ⟨C, i, hf, hi, he⟩ := fromTest_eq_comp p m j
  subst j
  rw [he, AddMonoidHom.comp_apply, push_fromCurve]
  simp only [Category.assoc, fromTest_comp q C.model (C.inclusion ≫ f) m i,
    AddMonoidHom.comp_apply]

@[simp]
theorem push_id : push p p (𝟙 X) = AddMonoidHom.id _ := by
  have := p.arithmetic_jacobson
  apply hom_ext p
  · intro a
    rw [push_cycles, ZeroCycle.push_id]
    rfl
  intro C a
  rw [push_fromCurve]
  simp only [Category.comp_id, fromTest_inclusion, AddMonoidHom.id_apply]

theorem push_comp (r : Z ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r]
    [QuasiCompact r] [IsSeparated r] (g : Y ⟶ Z) [IsFinite g] :
    push p r (f ≫ g) = (push q r g).comp (push p q f) := by
  have := q.arithmetic_jacobson
  have := r.arithmetic_jacobson
  apply hom_ext p
  · intro a
    rw [AddMonoidHom.comp_apply, push_cycles, push_cycles, push_cycles, ZeroCycle.push_comp,
      AddMonoidHom.comp_apply]
  intro C a
  rw [AddMonoidHom.comp_apply, push_fromCurve, push_fromCurve, push_fromTest]
  simp only [Category.assoc]

theorem reciprocity_push [IsIntegral X] [IsIntegral Y] {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω]
    [Field Ω'] [IsSepClosed Ω'] (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)
    (a : Classes p) :
    abelianFundamentalGroupHom z f y (reciprocity p z a).toMul =
      (reciprocity q y (push p q f a)).toMul := by
  let θ := abelianFundamentalGroupHom z f y
  have := q.arithmetic_jacobson
  have he : (fun b ↦ θ (reciprocity p z b).toMul) =
      (fun b ↦ (reciprocity q y (push p q f b)).toMul) := by
    apply (cycles_dense p).equalizer
      (θ.continuous.comp (continuous_reciprocity p z))
      ((continuous_reciprocity q y).comp (continuous_push p q f))
    funext b
    change θ (reciprocity p z (cycles p b)).toMul =
      (reciprocity q y (push p q f (cycles p b))).toMul
    rw [push_cycles, reciprocity_cycles, reciprocity_cycles]
    exact artin_push p z q y f b
  exact congr_fun he a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
