/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Classes
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.IncidentCurve
public import Nyll.SchemeTheory.Cycles.Zero.FieldPoint
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular

/-! # Generation of arithmetic zero cycles by horizontal curves

A horizontal curve through a regular closed point can be chosen with
a branch of residue degree one. In particular, the sum of pushforwards
is onto already before imposing any relations.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] curveDecidable

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p]

/-- The group of finite families of zero cycles on normalized closed curves. -/
abbrev CurveCycleSum := ⨁ C : ClosedCurve p, ZeroCycle C.normalized

/-- Sum of the pushforwards along the finite maps to the scheme. -/
def sumCurvePush : CurveCycleSum p →+ ZeroCycle X :=
  let := p.arithmetic_jacobson
  DirectSum.toAddMonoid fun C : ClosedCurve p => ZeroCycle.push C.inclusion

@[simp]
theorem sumCurvePush_of (C : ClosedCurve p) (x : ZeroCycle C.normalized) :
    let := p.arithmetic_jacobson
    sumCurvePush p (DirectSum.of (fun D : ClosedCurve p => ZeroCycle D.normalized) C x) =
      ZeroCycle.push C.inclusion x := by
  intro jac
  exact DirectSum.toAddMonoid_of (fun D : ClosedCurve p => ZeroCycle.push D.inclusion) C x

variable [QuasiCompact p] [IsSeparated p] [IsIntegral X] [IsDominant p]

theorem exists_curveCycle_point (x : closedPoints X)
    (hx : IsRegularLocalRing (X.presheaf.stalk x.val)) :
    let := p.arithmetic_jacobson
    ∃ (C : ClosedCurve p) (a : ZeroCycle C.normalized),
      ZeroCycle.push C.inclusion a = ZeroCycle.point x := by
  intro jac
  obtain ⟨C, y, hy, -, -⟩ := exists_horizontal_meeting p x hx ⊤ (by trivial)
  have := C.base.arithmetic_jacobson
  have : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  have : LocallyOfFiniteType (y ≫ C.inclusion) := hy.symm ▸ inferInstanceAs
    (LocallyOfFiniteType (X.fromSpecResidueField x.val))
  have := locallyOfFiniteType_of_comp y C.inclusion
  refine ⟨C, ZeroCycle.fieldPoint (k := X.residueField x.val) y, ?_⟩
  rw [← ZeroCycle.fieldPoint_comp]
  exact (show ZeroCycle.fieldPoint (k := X.residueField x.val) (y ≫ C.inclusion) =
    ZeroCycle.fieldPoint (k := X.residueField x.val) (X.fromSpecResidueField x.val)
    by congr 1).trans (ZeroCycle.fieldPoint_fromSpecResidueField x)

theorem sumCurvePush_surjective (hX : IsRegular X) : Function.Surjective (sumCurvePush p) := by
  let := p.arithmetic_jacobson
  choose C a ha using fun x : closedPoints X =>
    exists_curveCycle_point p x (((isRegular_iff_regular_stalks X).mp hX).2 x.val)
  let s : ZeroCycle X →+ CurveCycleSum p := ZeroCycle.lift fun x =>
    DirectSum.of (fun D : ClosedCurve p => ZeroCycle D.normalized) (C x) (a x)
  have h : (sumCurvePush p).comp s = AddMonoidHom.id _ := by
    apply ZeroCycle.hom_ext
    intro x
    rw [AddMonoidHom.comp_apply]
    unfold s
    rw [ZeroCycle.lift_point, sumCurvePush_of]
    exact ha x
  exact fun x => ⟨s x, DFunLike.congr_fun h x⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
