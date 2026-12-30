/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorPoint

/-! # Cycle classes from the local fundamental classes

Use the inverse image of one under the local degree isomorphism.
All global maps come from extension of supports. Their kernels can
be tested before passing to the coniveau cokernel.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

variable [JacobsonSpace X] {d : ℕ}
    (e : ∀ x : closedPoints U.toScheme, InteriorPointH x d ≃+ ℤ)

/-- Representatives of interior cycles in the closed-point sum. -/
def interiorCycleLift (I : Modulus U) :
    ZeroCycle U.toScheme →+ ⨁ y : closedPoints X, PointH (relativeMilnor I.val d) y.val d :=
  ZeroCycle.lift fun x => interiorLocal I x d ((e x).symm 1)

@[simp]
theorem interiorCycleLift_point (I : Modulus U) (x : closedPoints U.toScheme) :
    interiorCycleLift e I (ZeroCycle.point x) = interiorLocal I x d ((e x).symm 1) :=
  ZeroCycle.lift_point _ x

theorem interiorCycleLift_smul (I : Modulus U) (x : closedPoints U.toScheme)
    (a : InteriorPointH x d) :
    interiorCycleLift e I (e x a • ZeroCycle.point x) = interiorLocal I x d a := by
  rw [map_zsmul, interiorCycleLift_point, ← map_zsmul, ← map_zsmul, zsmul_eq_mul,
    mul_one, Int.cast_id, AddEquiv.symm_apply_apply]

/-- The cycle map defined by forgetting supports. -/
def interiorCycle (I : Modulus U) : ZeroCycle U.toScheme →+ Classes I.val d :=
  (classesLocalMap I.val d).comp (interiorCycleLift e I)

theorem interiorCycle_point (I : Modulus U) (x : closedPoints U.toScheme) :
    interiorCycle e I (ZeroCycle.point x) = interiorPointClass I x d ((e x).symm 1) := by
  rw [interiorCycle, AddMonoidHom.comp_apply, interiorCycleLift_point]
  rfl

theorem transition_interiorCycle {I J : Modulus U} (h : I ≤ J) (a : ZeroCycle U.toScheme) :
    transition (I := I.val) (J := J.val) h d (interiorCycle e I a) =
      interiorCycle e J a := by
  suffices t : (transition (I := I.val) (J := J.val) h d).comp (interiorCycle e I) =
      interiorCycle e J from DFunLike.congr_fun t a
  apply ZeroCycle.hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, interiorCycle_point, interiorCycle_point,
    transition_interiorPointClass h]

/-- The simultaneous cycle class at all ideals. -/
def interiorCycleLimit : ZeroCycle U.toScheme →+ classGroup U d :=
  ZeroCycle.lift fun x => interiorPointLimit x d ((e x).symm 1)

theorem projection_interiorCycleLimit (I : Modulus U) (a : ZeroCycle U.toScheme) :
    projection U d I (interiorCycleLimit e a) = interiorCycle e I a := by
  suffices t : (projection U d I).comp (interiorCycleLimit e) = interiorCycle e I from
    DFunLike.congr_fun t a
  apply ZeroCycle.hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, interiorCycleLimit, ZeroCycle.lift_point,
    projection_interiorPointLimit, interiorCycle_point]

variable [IsNoetherian X] {n : ℕ}
    (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (g : ∀ x : closedPoints U.toScheme, InteriorPointH x (n + 1) ≃+ ℤ)

include hd in
theorem interiorCycle_ker (I : Modulus U) :
    (interiorCycle g I).ker =
      (coniveauDifferential (relativeMilnor I.val (n + 1)) n).range.comap
        (interiorCycleLift g I) := by
  rw [← classesLocalMap_ker I.val hd]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito
