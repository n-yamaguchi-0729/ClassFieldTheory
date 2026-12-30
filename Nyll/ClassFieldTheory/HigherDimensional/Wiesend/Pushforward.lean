/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestComposition
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Reciprocity

/-! # Finite pushforward and norms on the geometric class group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

theorem imageCurve_base {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    (hf : f ≫ q = p) (C : ClosedCurve p) :
    (C.inclusion ≫ f) ≫ q = C.base := by rw [Category.assoc, hf, C.inclusion_base]

variable {k : Type u} [Field k] [Finite k] {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [IsFinite f] (hf : f ≫ q = p)

include hf in
/-- The extension of the pushforward on cycles is prescribed on entire
curve groups. This gives uniqueness before taking the separated quotient. -/
theorem existsUnique_push :
    let := LocallyOfFiniteType.jacobsonSpace q
    ∃! N : Classes p →+ Classes q, Continuous N ∧
      (∀ a, N (cycles p a) = cycles q (ZeroCycle.push f a)) ∧
      (∀ C a, N (fromCurve p C a) =
        fromTest q C.base (C.inclusion ≫ f) (imageCurve_base p q f hf C) a) := by
  intro jac
  have := LocallyOfFiniteType.jacobsonSpace p
  apply existsUnique_lift p ((cycles q).comp (ZeroCycle.push f))
    (fun C ↦ fromTest q C.base (C.inclusion ≫ f) (imageCurve_base p q f hf C))
    (fun C ↦ continuous_fromTest _ _ _ _)
  intro C x
  rw [← curveCycles_point, fromTest_cycles, ZeroCycle.push_comp, AddMonoidHom.comp_apply]
  rfl

/-- Finite pushforward. For a finite étale cover this is the norm. -/
def push : Classes p →+ Classes q :=
  let := LocallyOfFiniteType.jacobsonSpace q
  (existsUnique_push p q f hf).choose

theorem continuous_push : Continuous (push p q f hf) :=
  (existsUnique_push p q f hf).choose_spec.1.1

theorem push_cycles (a : ZeroCycle X) :
    let := LocallyOfFiniteType.jacobsonSpace q
    push p q f hf (cycles p a) = cycles q (ZeroCycle.push f a) :=
  (existsUnique_push p q f hf).choose_spec.1.2.1 a

theorem push_point (x : closedPoints X) :
    let := LocallyOfFiniteType.jacobsonSpace q
    push p q f hf (cycles p (ZeroCycle.point x)) =
      f.residueDegree x.val • cycles q (ZeroCycle.point (f.onClosedPoints x)) := by
  intro jac
  rw [push_cycles, ZeroCycle.push_point, map_nsmul]

theorem push_fromCurve (C : ClosedCurve p) (a : CurveClasses C.base) :
    push p q f hf (fromCurve p C a) =
      fromTest q C.base (C.inclusion ≫ f) (imageCurve_base p q f hf C) a :=
  (existsUnique_push p q f hf).choose_spec.1.2.2 C a

theorem degree_push (a : Classes p) : degree q (push p q f hf a) = degree p a := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have he : (degree q).comp (push p q f hf) = degree p := by
    apply continuous_hom_ext p ((continuous_degree q).comp (continuous_push p q f hf))
      (continuous_degree p)
    intro x
    rw [AddMonoidHom.comp_apply, push_cycles, degree_cycles, degree_cycles]
    have h := DFunLike.congr_fun (ZeroCycle.degree_push f q) (ZeroCycle.point x)
    rw [hf] at h
    exact h
  exact DFunLike.congr_fun he a

/-- Functoriality for the full reciprocity maps, with arbitrary geometric
base points on the source and the target. -/
theorem reciprocity_push [IsIntegral X] [IsIntegral Y]
    {L M : Type u} [Field L] [Field M] [IsSepClosed L] [IsSepClosed M]
    (z : Spec (.of L) ⟶ X) (y : Spec (.of M) ⟶ Y) (a : Classes p) :
    abelianFundamentalGroupHom z f y (reciprocity p z a).toMul =
      (reciprocity q y (push p q f hf a)).toMul := by
  let θ := abelianFundamentalGroupHom z f y
  have := LocallyOfFiniteType.jacobsonSpace q
  have he : (fun b ↦ θ (reciprocity p z b).toMul) =
      (fun b ↦ (reciprocity q y (push p q f hf b)).toMul) := by
    apply (cycles_dense p).equalizer
      (θ.continuous.comp (continuous_reciprocity p z))
      ((continuous_reciprocity q y).comp (continuous_push p q f hf))
    funext b
    change θ (reciprocity p z (cycles p b)).toMul =
      (reciprocity q y (push p q f hf (cycles p b))).toMul
    rw [push_cycles, reciprocity_cycles, reciprocity_cycles]
    exact artin_push p z q y f b
  exact congr_fun he a


variable [QuasiCompact p] [IsSeparated p]

section Tests

attribute [local instance] IsVariety.toIsIntegral

variable (c : Z ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

private theorem fromTest_congr {i j : Z ⟶ X} [IsFinite i] [IsFinite j] (hi : i ≫ p = c)
    (hj : j ≫ p = c) (he : i = j) : fromTest p c i hi = fromTest p c j hj := by
  subst j
  rfl

/-- Finite pushforward on any smooth test curve is obtained by postcomposition. -/
theorem push_fromTest (i : Z ⟶ X) [IsFinite i] (hi : i ≫ p = c)
    (h : (i ≫ f) ≫ q = c) (a : CurveClasses c) :
    push p q f hf (fromTest p c i hi a) = fromTest q c (i ≫ f) h a := by
  obtain ⟨C, g, _, hg, e, ht⟩ := fromTest_eq_comp p c i hi
  have he : g ≫ C.inclusion ≫ f = i ≫ f := by rw [← Category.assoc, hg]
  have hb : (g ≫ C.inclusion ≫ f) ≫ q = c := by rw [he, h]
  rw [ht, AddMonoidHom.comp_apply, push_fromCurve,
    ← fromTest_congr q c hb h he,
    fromTest_comp c C.base q g (C.inclusion ≫ f) e (imageCurve_base p q f hf C) hb]
  rfl

end Tests

theorem push_id : push p p (𝟙 X) (Category.id_comp p) = AddMonoidHom.id _ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  apply hom_ext p
  · intro a
    rw [push_cycles, ZeroCycle.push_id]
    rfl
  intro C a
  rw [push_fromCurve, fromTest_congr p C.base _ C.inclusion_base (Category.comp_id _),
    fromTest_inclusion]
  rfl

omit [QuasiCompact p] [IsSeparated p] in
/-- The norm of a tower is the composite of the norms, before
quotienting by the connected component. -/
theorem push_comp (r : Z ⟶ Spec (.of k)) [LocallyOfFiniteType r] [QuasiCompact r] [IsSeparated r]
    (g : Y ⟶ Z) [IsFinite g] (hg : g ≫ r = q) (h : (f ≫ g) ≫ r = p) :
    push p r (f ≫ g) h = (push q r g hg).comp (push p q f hf) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace r
  apply hom_ext p
  · intro a
    rw [AddMonoidHom.comp_apply, push_cycles, push_cycles, push_cycles, ZeroCycle.push_comp,
      AddMonoidHom.comp_apply]
  intro C a
  have hb' : ((C.inclusion ≫ f) ≫ g) ≫ r = C.base := by
    rw [Category.assoc, hg, imageCurve_base p q f hf]
  rw [AddMonoidHom.comp_apply, push_fromCurve, push_fromCurve, push_fromTest _ _ _ _ _ _ _ hb',
    fromTest_congr r C.base hb' (imageCurve_base p r (f ≫ g) h C) (Category.assoc _ _ _)]

end HigherDimensionalClassFieldTheory.Wiesend
