/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ConiveauTransition
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InverseLimit
public import Nyll.SchemeTheory.Nisnevich.MilnorPointInterior
public import Nyll.SchemeTheory.Cycles.Zero.Pushforward

/-! # Interior point classes in the Kato–Saito group

Outside the boundary every local term is intrinsic to the absolute
Milnor sheaf. Its inverse image under the coefficient inclusion
therefore gives compatible classes for all ambient ideals.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

/-- The absolute local term at a point of the open, in the compactification. -/
abbrev InteriorPointH (x : closedPoints U.toScheme) (d : ℕ) :=
  PointH (absolute (RingMilnor.symbolsFunctor d) X) (U.ι x.val) d

/-- Relative local cohomology at the same point is canonically the absolute group. -/
def interiorPointEquiv (I : Modulus U) (x : closedPoints U.toScheme) (d : ℕ) :
    PointH (relativeMilnor I.val d) (U.ι x.val) d ≃+ InteriorPointH x d :=
  milnorPointInclusionEquiv I.val (U.ι x.val)
    ((isModulus_iff U _).mp I.property _ x.val.property) d d

variable [JacobsonSpace X] {d : ℕ} {I J : Modulus U}

open Classical in
/-- Lift the contribution of one interior point to the closed-point
sum on the compactification. -/
def interiorLocal (I : Modulus U) (x : closedPoints U.toScheme) (d : ℕ) :
    InteriorPointH x d →+ ⨁ y : closedPoints X, PointH (relativeMilnor I.val d) y.val d :=
  (DirectSum.of (fun y : closedPoints X => PointH (relativeMilnor I.val d) y.val d)
    (U.ι.onClosedPoints x)).comp (interiorPointEquiv I x d).symm.toAddMonoidHom

theorem localSumMap_interiorLocal (e : I ≤ J) (x : closedPoints U.toScheme)
    (a : InteriorPointH x d) :
    localSumMap (relax (RingMilnor.symbolsFunctor d) (show I.val ≤ J.val from e)) d
      (interiorLocal I x d a) = interiorLocal J x d a := by
  classical
  refine (localSumMap_of (relax (RingMilnor.symbolsFunctor d) (show I.val ≤ J.val from e))
    (U.ι.onClosedPoints x) ((interiorPointEquiv I x d).symm a)).trans ?_
  exact congrArg (DirectSum.of (fun y : closedPoints X => PointH (relativeMilnor J.val d) y.val d)
    (U.ι.onClosedPoints x)) (pointMap_relax_milnorPointInclusionEquiv_symm
      (show I.val ≤ J.val from e) ((isModulus_iff U _).mp I.property _ x.val.property)
      ((isModulus_iff U _).mp J.property _ x.val.property) a)

/-- Map the absolute local group of one interior point to global cohomology. -/
def interiorPointClass (I : Modulus U) (x : closedPoints U.toScheme) (d : ℕ) :
    InteriorPointH x d →+ Classes I.val d :=
  (classesLocalMap I.val d).comp (interiorLocal I x d)

theorem transition_interiorPointClass (e : I ≤ J) (x : closedPoints U.toScheme)
    (a : InteriorPointH x d) :
    transition (I := I.val) (J := J.val) e d (interiorPointClass I x d a) =
      interiorPointClass J x d a := by
  rw [interiorPointClass, AddMonoidHom.comp_apply, transition_classesLocalMap,
    localSumMap_interiorLocal e]
  rfl

/-- A local class at an interior point defines a point of the full inverse limit. -/
def interiorPointLimit (x : closedPoints U.toScheme) (d : ℕ) :
    InteriorPointH x d →+ classGroup U d where
  toFun a := ⟨fun i => interiorPointClass (OrderDual.ofDual i) x d a,
    fun i j e => transition_interiorPointClass (I := OrderDual.ofDual j)
      (J := OrderDual.ofDual i) e x a⟩
  map_zero' := classGroup_ext U d fun I => map_zero (interiorPointClass I x d)
  map_add' a b := classGroup_ext U d fun I => map_add (interiorPointClass I x d) a b

theorem projection_interiorPointLimit (I : Modulus U) (x : closedPoints U.toScheme)
    (a : InteriorPointH x d) :
    projection U d I (interiorPointLimit x d a) = interiorPointClass I x d a := rfl

end HigherDimensionalClassFieldTheory.KatoSaito
