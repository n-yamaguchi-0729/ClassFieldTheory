/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorGeneration

/-! # Coordinates of a cycle before quotienting by coniveau relations -/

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

variable (I : Modulus U)

/-- Read the multiplicity at a closed point of the open from its
relative local cohomology class. -/
def interiorCoordinate (x : closedPoints U.toScheme) :
    PointH (relativeMilnor I.val d) (U.ι x.val) d ≃+ ℤ :=
  (interiorPointEquiv I x d).trans (e x)

theorem interiorCoordinate_lift (x : closedPoints U.toScheme) (a : ZeroCycle U.toScheme) :
    interiorCoordinate e I x (interiorCycleLift e I a (U.ι.onClosedPoints x)) = a x := by
  classical
  let f := DFinsupp.evalAddMonoidHom
    (β := fun y : closedPoints X => PointH (relativeMilnor I.val d) y.val d)
    (U.ι.onClosedPoints x)
  let g : ZeroCycle U.toScheme →+ ℤ :=
    { toFun := fun b => b x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  suffices h : (interiorCoordinate e I x).toAddMonoidHom.comp
      (f.comp (interiorCycleLift e I)) = g from DFunLike.congr_fun h a
  apply ZeroCycle.hom_ext
  intro y
  change interiorCoordinate e I x
    (interiorCycleLift e I (ZeroCycle.point y) (U.ι.onClosedPoints x)) = ZeroCycle.point y x
  rw [interiorCycleLift_point]
  change interiorCoordinate e I x
    (DirectSum.of (fun z : closedPoints X => PointH (relativeMilnor I.val d) z.val d)
      (U.ι.onClosedPoints y) ((interiorPointEquiv I y d).symm ((e y).symm 1))
        (U.ι.onClosedPoints x)) = Finsupp.single y (1 : ℤ) x
  by_cases h : x = y
  · subst y
    erw [DirectSum.of_eq_same, interiorCoordinate, AddEquiv.trans_apply,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Finsupp.single_eq_same]
  have he : U.ι.onClosedPoints x ≠ U.ι.onClosedPoints y :=
    fun he => h (Subtype.ext (U.ι.isOpenEmbedding.injective
      (congrArg (fun y : closedPoints X => y.val) he)))
  erw [DirectSum.of_eq_of_ne _ _ _ he, map_zero, Finsupp.single_eq_of_ne h]

theorem interiorCycleLift_outside (y : closedPoints X) (hy : y.val ∉ U)
    (a : ZeroCycle U.toScheme) : interiorCycleLift e I a y = 0 := by
  classical
  let f := DFinsupp.evalAddMonoidHom
    (β := fun z : closedPoints X => PointH (relativeMilnor I.val d) z.val d) y
  suffices h : f.comp (interiorCycleLift e I) = 0 from DFunLike.congr_fun h a
  apply ZeroCycle.hom_ext
  intro x
  change interiorCycleLift e I (ZeroCycle.point x) y = 0
  rw [interiorCycleLift_point]
  have h : y ≠ U.ι.onClosedPoints x := by
    rintro rfl
    exact hy x.val.property
  exact DirectSum.of_eq_of_ne _ _ _ h

theorem interiorCycleLift_injective : Function.Injective (interiorCycleLift e I) := by
  intro a b h
  ext x
  rw [← interiorCoordinate_lift e I x a, h, interiorCoordinate_lift]

theorem mem_interiorCycleLift_range_iff
    (b : ⨁ y : closedPoints X, PointH (relativeMilnor I.val d) y.val d) :
    b ∈ (interiorCycleLift e I).range ↔ ∀ y : closedPoints X, y.val ∉ U → b y = 0 := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ y hy
    exact interiorCycleLift_outside e I y hy a
  intro h
  rw [← DirectSum.sum_support_of b]
  apply AddSubgroup.sum_mem
  intro y _
  by_cases hy : y.val ∈ U
  · exact interiorCycleLift_of_mem e I y hy _
  rw [h y hy, map_zero]
  exact AddSubgroup.zero_mem _

end HigherDimensionalClassFieldTheory.KatoSaito
