/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TestCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricClassGroup

/-! # Pushing the geometric Wiesend group of a vertical scheme to an arithmetic scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Y X : Scheme.{u}} (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : Y ⟶ Spec (.of (PrimeField v))) [LocallyOfFiniteType c]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (f : Y ⟶ X) [IsFinite f]

theorem existsUnique_fromVertical :
    let := p.arithmetic_jacobson
    ∃! t : Wiesend.Classes c →+ Classes p, Continuous t ∧
      (∀ a, t (Wiesend.cycles c a) = cycles p (ZeroCycle.push f a)) ∧
      (∀ C a, t (Wiesend.fromCurve c C a) =
        fromTest p (.vertical v C.base) (C.inclusion ≫ f) a) := by
  intro jac
  have := LocallyOfFiniteType.jacobsonSpace c
  apply Wiesend.existsUnique_lift c ((cycles p).comp (ZeroCycle.push f))
    (fun C ↦ fromTest p (.vertical v C.base) (C.inclusion ≫ f))
    (fun C ↦ continuous_fromTest _ _ _)
  intro C x
  rw [← curveCycles_point]
  exact (fromTest_cycles p (.vertical v C.base) (C.inclusion ≫ f) (ZeroCycle.point x)).trans
    (by rw [ZeroCycle.push_comp]; rfl)

/-- Geometric-to-arithmetic transfer, including the local classes at infinity. -/
def fromVertical : Wiesend.Classes c →+ Classes p := (existsUnique_fromVertical v c p f).choose

theorem continuous_fromVertical : Continuous (fromVertical v c p f) :=
  (existsUnique_fromVertical v c p f).choose_spec.1.1

theorem fromVertical_cycles (a : ZeroCycle Y) :
    let := p.arithmetic_jacobson
    fromVertical v c p f (Wiesend.cycles c a) = cycles p (ZeroCycle.push f a) :=
  (existsUnique_fromVertical v c p f).choose_spec.1.2.1 a

theorem fromVertical_fromCurve (C : Wiesend.ClosedCurve c) (a : CurveClasses C.base) :
    fromVertical v c p f (Wiesend.fromCurve c C a) =
      fromTest p (.vertical v C.base) (C.inclusion ≫ f) a :=
  (existsUnique_fromVertical v c p f).choose_spec.1.2.2 C a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
