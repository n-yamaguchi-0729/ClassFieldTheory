/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FibreLift

/-! # Orbits of lifted points under a pullback fundamental group -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S D : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

private theorem lift_pullback_eq (i : S ⟶ X) (y : Spec (.of Ω) ⟶ S) (A : FiniteEtale X)
    (a : (fiber (y ≫ i)).obj A) (x : Spec (.of Ω) ⟶ ((pullback i).obj A).left)
    (hx : x ≫ Limits.pullback.fst A.hom i = (fiberObjEquivHom (y ≫ i) A a).left)
    (hy : x ≫ Limits.pullback.snd A.hom i = y) :
    x = (fiberObjEquivHom y ((pullback i).obj A) ((pullbackFiberIso i y).inv.app A a)).left := by
  apply Limits.pullback.hom_ext (f := A.hom) (g := i)
  · refine hx.trans ?_
    have h := pullbackFiberIso_hom_fiberObjEquivHom_left i y A
      ((pullbackFiberIso i y).inv.app A a)
    have he : (pullbackFiberIso i y).hom.app A ((pullbackFiberIso i y).inv.app A a) = a :=
      FintypeCat.inv_hom_id_apply ((pullbackFiberIso i y).app A) a
    rw [he] at h
    exact h
  · exact hy.trans (Over.w (fiberObjEquivHom y ((pullback i).obj A)
      ((pullbackFiberIso i y).inv.app A a))).symm

/-- A path in a connected scheme joining two lifts in the pullback realizes
the prescribed motion in the fibre of the original cover. -/
theorem exists_smul_pullback_of_connected_lifts [ConnectedSpace D]
    (i : S ⟶ X) (y : Spec (.of Ω) ⟶ S) (A : FiniteEtale X)
    (a b : (fiber (y ≫ i)).obj A)
    (s : D ⟶ S) (l : D ⟶ A.left) (h : l ≫ A.hom = s ≫ i)
    (u v : Spec (.of Ω) ⟶ D) (hu : u ≫ s = y) (hv : v ≫ s = y)
    (ha : u ≫ l = (fiberObjEquivHom (y ≫ i) A a).left)
    (hb : v ≫ l = (fiberObjEquivHom (y ≫ i) A b).left) :
    ∃ g : π₁ᵉᵗ(y), fundamentalGroupHom i y g • a = b := by
  let j := Limits.pullback.lift l s h
  let e := pullbackFiberIso i y
  have hj := Limits.pullback.lift_fst l s h
  have hj' := Limits.pullback.lift_snd l s h
  obtain ⟨g, hg⟩ := exists_smul_of_connected_lifts ((pullback i).obj A) j u v y
    (e.inv.app A a) (e.inv.app A b)
    (lift_pullback_eq i y A a (u ≫ j)
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hj).trans ha))
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hj').trans hu)))
    (lift_pullback_eq i y A b (v ≫ j)
      ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hj).trans hb))
      ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hj').trans hv)))
  refine ⟨g, ?_⟩
  have he (x : (fiber (y ≫ i)).obj A) : e.hom.app A (e.inv.app A x) = x :=
    FintypeCat.inv_hom_id_apply (e.app A) x
  have ht := pullbackFiberIso_hom_fundamentalGroupHom_apply i y g A (e.inv.app A a)
  exact (congrArg (fun x ↦ fundamentalGroupHom i y g • x) (he a).symm).trans
    (ht.symm.trans ((congrArg (e.hom.app A) hg).trans (he b)))

end AlgebraicGeometry.FiniteEtale
