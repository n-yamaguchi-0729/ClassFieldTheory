/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.BaseIndependence
public import Nyll.SchemeTheory.Cycles.Zero.FieldPoint
public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # Pushing rational equivalences across changes of ground field -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k L : Type u} [Field k] [Field L] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of L)) [IsProper q]
    (f : X ⟶ Y) [IsProper f]

/-- A proper map preserves equivalence of zero-cycles even if the two
schemes are presented over different fields. -/
theorem classOf_push_eq {a b : ZeroCycle X} (h : classOf p a = classOf p b) :
    let := LocallyOfFiniteType.jacobsonSpace q
    classOf q (ZeroCycle.push f a) = classOf q (ZeroCycle.push f b) := by
  intro jac
  rw [← push_classOf (f ≫ q) q f rfl, ← push_classOf (f ≫ q) q f rfl,
    ← changeField_classOf p, ← changeField_classOf p (f ≫ q) b, h]

/-- Two rational points on a scheme whose degree map is injective are
rationally equivalent after any proper pushforward. -/
theorem classOf_fieldPoint_eq (hd : Function.Injective (degree p))
    (x y : Spec (.of k) ⟶ X) [LocallyOfFiniteType x] [LocallyOfFiniteType y]
    (hx : x ≫ p = 𝟙 _) (hy : y ≫ p = 𝟙 _) :
    let := LocallyOfFiniteType.jacobsonSpace q
    classOf q (ZeroCycle.fieldPoint (x ≫ f)) = classOf q (ZeroCycle.fieldPoint (y ≫ f)) := by
  intro jac
  have := LocallyOfFiniteType.jacobsonSpace p
  rw [ZeroCycle.fieldPoint_comp, ZeroCycle.fieldPoint_comp]
  apply classOf_push_eq p q f
  apply hd
  rw [degree_classOf, degree_classOf, ZeroCycle.degree_fieldPoint x p hx,
    ZeroCycle.degree_fieldPoint y p hy]

end AlgebraicGeometry.ChowZero
