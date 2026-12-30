/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.BaseIndependence

/-! # Proper pushforward independent of ground fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k L : Type u} [Field k] [Field L] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of L)) [IsProper q] (p : X ⟶ Spec (.of k)) [IsProper p]
    (f : Y ⟶ X) [IsProper f]

/-- Push along any proper map, without choosing a homomorphism of ground fields. -/
def intrinsicPush : ChowZero q →+ ChowZero p :=
  (push (f ≫ p) p f rfl).comp (changeField q (f ≫ p))

/-- On a representative this is the original pushforward of zero-cycles. -/
@[simp]
theorem intrinsicPush_classOf (a : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace p
    intrinsicPush q p f (classOf q a) = classOf p (ZeroCycle.push f a) := by
  intro jac
  rw [intrinsicPush, AddMonoidHom.comp_apply, changeField_classOf, push_classOf]

/-- A zero-cycle rationally equivalent to zero remains so after pushforward. -/
theorem classOf_push_eq_zero (a : ZeroCycle Y) (ha : classOf q a = 0) :
    let := LocallyOfFiniteType.jacobsonSpace p
    classOf p (ZeroCycle.push f a) = 0 := by
  intro h
  rw [← intrinsicPush_classOf q p f, ha, map_zero]

/-- Under a morphism over a common base the two pushforwards coincide. -/
theorem intrinsicPush_eq_push (r : Y ⟶ Spec (.of k)) [IsProper r] (h : f ≫ p = r) :
    intrinsicPush r p f = push r p f h := by
  apply hom_ext r
  intro x
  rw [intrinsicPush_classOf, push_classOf]

/-- The identity acts trivially. -/
@[simp]
theorem intrinsicPush_id : intrinsicPush p p (𝟙 X) = AddMonoidHom.id _ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  apply hom_ext p
  intro x
  rw [intrinsicPush_classOf, ZeroCycle.push_id]
  rfl

/-- Intrinsic pushforwards are functorial, even for three unrelated fields. -/
theorem intrinsicPush_comp {F : Type u} [Field F] {Z : Scheme.{u}}
    (r : Z ⟶ Spec (.of F)) [IsProper r] (g : Z ⟶ Y) [IsProper g] :
    intrinsicPush r p (g ≫ f) = (intrinsicPush q p f).comp (intrinsicPush r q g) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  apply hom_ext r
  intro x
  rw [AddMonoidHom.comp_apply, intrinsicPush_classOf, intrinsicPush_classOf,
    intrinsicPush_classOf, ZeroCycle.push_comp, AddMonoidHom.comp_apply]

end AlgebraicGeometry.ChowZero
