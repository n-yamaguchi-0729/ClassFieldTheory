/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointCoefficients

/-! # Transport of local cohomology by isomorphisms of coefficient sheaves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F G L : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- The induced equivalence of local cohomology groups at a point. -/
def pointMapEquiv (e : F ≅ G) (x : X) (n : ℕ) : PointH F x n ≃+ PointH G x n :=
  { pointMap e.hom x n with
    invFun := pointMap e.inv x n
    left_inv := fun a => by
      change pointMap e.inv x n (pointMap e.hom x n a) = a
      rw [← pointMap_comp, e.hom_inv_id, pointMap_id]
    right_inv := fun a => by
      change pointMap e.hom x n (pointMap e.inv x n a) = a
      rw [← pointMap_comp, e.inv_hom_id, pointMap_id] }

theorem pointMapEquiv_apply (e : F ≅ G) (x : X) (n : ℕ) (a : PointH F x n) :
    pointMapEquiv e x n a = pointMap e.hom x n a := rfl

theorem pointMapEquiv_symm_apply (e : F ≅ G) (x : X) (n : ℕ) (a : PointH G x n) :
    (pointMapEquiv e x n).symm a = pointMap e.inv x n a := rfl

end AlgebraicGeometry.Scheme.Nisnevich
