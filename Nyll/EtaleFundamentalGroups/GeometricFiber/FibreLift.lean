/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-! # Lifting actions on a finite étale cover through a connected family of lifts -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y D : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

private theorem section_value [IsFiniteEtale (𝟙 D)] (r : D ⟶ X) (A : FiniteEtale X)
    (t : FiniteEtale.mk (𝟙 D) ⟶ (pullback r).obj A)
    (u : Spec (.of Ω) ⟶ D) (z : Spec (.of Ω) ⟶ X) (hu : u ≫ r = z)
    (v : (fiber u).obj (FiniteEtale.mk (𝟙 D))) :
    (fiberObjEquivHom z A
      ((pullbackFiberIso r u ≪≫ eqToIso (congrArg fiber hu)).hom.app A
        ((fiber u).map t v))).left = u ≫ t.left ≫ Limits.pullback.fst A.hom r := by
  subst z
  rw [eqToIso_refl, Iso.trans_refl, pullbackFiberIso_hom_fiberObjEquivHom_left,
    ← fiberObjEquivHom_naturality]
  have h := Over.w (fiberObjEquivHom u (FiniteEtale.mk (𝟙 D)) v)
  change (fiberObjEquivHom u (FiniteEtale.mk (𝟙 D)) v).left ≫ 𝟙 D = u at h
  have h' : (fiberObjEquivHom u (FiniteEtale.mk (𝟙 D)) v).left = u :=
    (Category.comp_id _).symm.trans h
  exact (Category.assoc _ _ _).trans (congrArg (· ≫ t.left ≫ Limits.pullback.fst A.hom r) h')

/-- Two lifts to a finite étale cover are in the same orbit if they are joined
by a connected scheme mapping to the cover. The joining scheme need not itself
be finite étale. -/
theorem exists_smul_of_connected_lifts [ConnectedSpace D] (A : FiniteEtale X)
    (j : D ⟶ A.left) (u v : Spec (.of Ω) ⟶ D)
    (z : Spec (.of Ω) ⟶ X) (a b : (fiber z).obj A)
    (ha : u ≫ j = (fiberObjEquivHom z A a).left)
    (hb : v ≫ j = (fiberObjEquivHom z A b).left) :
    ∃ g : π₁ᵉᵗ(z), g • a = b := by
  have : IsFiniteEtale (𝟙 D) := ⟨⟩
  let r := j ≫ A.hom
  have hu : u ≫ r = z := by
    rw [← Category.assoc, ha]
    exact Over.w (fiberObjEquivHom z A a)
  have hv : v ≫ r = z := by
    rw [← Category.assoc, hb]
    exact Over.w (fiberObjEquivHom z A b)
  let t : FiniteEtale.mk (𝟙 D) ⟶ (pullback r).obj A := MorphismProperty.Over.homMk
    (Limits.pullback.lift j (𝟙 D) (Category.id_comp r).symm) (Limits.pullback.lift_snd _ _ _)
  have ht : t.left ≫ Limits.pullback.fst A.hom r = j := Limits.pullback.lift_fst _ _ _
  let e := (nonempty_fiber_iso u v).some
  let U := pullbackFiberIso r u ≪≫ eqToIso (congrArg fiber hu)
  let V := pullbackFiberIso r v ≪≫ eqToIso (congrArg fiber hv)
  let m := Functor.isoWhiskerLeft (pullback r) e
  let p := FiniteEtale.mk (𝟙 D)
  let x : (fiber u).obj p := (fiberObjEquivHom u p).symm (Over.homMk u (Category.comp_id u))
  let y := e.hom.app p x
  have h₁ : U.hom.app A ((fiber u).map t x) = a := by
    apply (fiberObjEquivHom z A).injective
    apply Over.OverMorphism.ext
    exact (section_value r A t u z hu x).trans ((congrArg (u ≫ ·) ht).trans ha)
  have h₂ : V.hom.app A ((fiber v).map t y) = b := by
    apply (fiberObjEquivHom z A).injective
    apply Over.OverMorphism.ext
    exact (section_value r A t v z hv y).trans ((congrArg (v ≫ ·) ht).trans hb)
  refine ⟨Aut.of (U.symm ≪≫ m ≪≫ V), ?_⟩
  change V.hom.app A (e.hom.app _ (U.inv.app A a)) = b
  have hu' : U.inv.app A a = (fiber u).map t x :=
    (congrArg (U.inv.app A) h₁.symm).trans (FintypeCat.hom_inv_id_apply (U.app A) _)
  rw [hu']
  exact (congrArg (V.hom.app A) (ConcreteCategory.congr_hom (e.hom.naturality t) x)).trans h₂

end AlgebraicGeometry.FiniteEtale
