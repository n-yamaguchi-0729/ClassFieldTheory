/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Support
public import Mathlib.AlgebraicGeometry.Fiber

/-! # Testing homomorphisms on zero-cycles on closed fibres -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The fibre over a closed point is a closed subscheme. -/
theorem Scheme.Hom.isClosedImmersion_fiberι_of_closedPoint (y : closedPoints Y) :
    IsClosedImmersion (f.fiberι y.val) := by
  have : IsClosedImmersion (Y.fromSpecResidueField y.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp y.property
  exact inferInstanceAs (IsClosedImmersion (Limits.pullback.fst f (Y.fromSpecResidueField y.val)))

namespace ZeroCycle

variable [JacobsonSpace X] [JacobsonSpace Y] [LocallyOfFiniteType f]

/-- Every closed point comes from a point of its fibre with multiplicity one. -/
theorem exists_push_point_of_closedFibre (x : closedPoints X) :
    let y := f.onClosedPoints x
    let _ := f.isClosedImmersion_fiberι_of_closedPoint y
    ∃ z : closedPoints (f.fiber y.val), push (f.fiberι y.val) (point z) = point x := by
  intro y h
  apply exists_push_point_of_mem_range
  rw [Scheme.Hom.range_fiberι]
  exact rfl

/-- Two homomorphisms on zero-cycles agree if their pullbacks to every
closed fibre agree. -/
theorem hom_ext_closedFibres {A : Type*} [AddCommGroup A] {u v : ZeroCycle X →+ A}
    (h : ∀ y : closedPoints Y,
      let _ := f.isClosedImmersion_fiberι_of_closedPoint y
      u.comp (push (f.fiberι y.val)) = v.comp (push (f.fiberι y.val))) :
    u = v := by
  apply hom_ext
  intro x
  obtain ⟨z, hz⟩ := exists_push_point_of_closedFibre f x
  rw [← hz]
  exact DFunLike.congr_fun (h (f.onClosedPoints x)) (point z)

end ZeroCycle

end AlgebraicGeometry
