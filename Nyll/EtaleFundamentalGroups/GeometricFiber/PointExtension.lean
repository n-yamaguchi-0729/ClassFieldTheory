/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality

/-! # Transporting geometric fibres along a map of point fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} {E F : Type u} [Field E] [Field F] [IsSepClosed E] [IsSepClosed F]
    (x : Spec (.of E) ⟶ X) (y : Spec (.of F) ⟶ X)
    (i : Spec (.of F) ⟶ Spec (.of E)) (h : i ≫ x = y)

/-- Precompose a point of a finite étale scheme by the specified extension. -/
def extendFiber (h : i ≫ x = y) : fiber x ⟶ fiber y where
  app A := FintypeCat.homMk fun a => (fiberObjEquivHom y A).symm
    ((Over.homMk i h : Over.mk y ⟶ Over.mk x) ≫ fiberObjEquivHom x A a)
  naturality A B f := by
    ext a
    apply (fiberObjEquivHom y B).injective
    change fiberObjEquivHom y B ((fiberObjEquivHom y B).symm
      ((Over.homMk i h : Over.mk y ⟶ Over.mk x) ≫ fiberObjEquivHom x B ((fiber x).map f a))) =
        fiberObjEquivHom y B ((fiber y).map f ((fiberObjEquivHom y A).symm
          ((Over.homMk i h : Over.mk y ⟶ Over.mk x) ≫ fiberObjEquivHom x A a)))
    rw [Equiv.apply_symm_apply, ← fiberObjEquivHom_naturality y,
      Equiv.apply_symm_apply, ← fiberObjEquivHom_naturality x, Category.assoc]

variable [ConnectedSpace X]

/-- A map of geometric points gives an actual path of fibre functors.
The extension of point fields need not be algebraic. -/
def extendFiberIso (h : i ≫ x = y) : fiber x ≅ fiber y := by
  let e := (nonempty_fiber_iso x y).some
  have : IsIso (extendFiber x y i h ≫ e.inv) :=
    FibreFunctor.end_isIso (fiber x) (End.of (extendFiber x y i h ≫ e.inv))
  have := IsIso.of_isIso_comp_right (extendFiber x y i h) e.inv
  exact asIso (extendFiber x y i h)

theorem extendFiberIso_point (A : FiniteEtale X) (a : (fiber x).obj A) :
    (fiberObjEquivHom y A ((extendFiberIso x y i h).hom.app A a)).left =
      i ≫ (fiberObjEquivHom x A a).left := by
  change ((fiberObjEquivHom y A) ((fiberObjEquivHom y A).symm _)).left = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Two actual actions on points agree after transport whenever the
corresponding endomorphisms of the point fields commute with the extension. -/
theorem conjAut_extendFiberIso (a : π₁ᵉᵗ(x)) (b : π₁ᵉᵗ(y))
    (s : Spec (.of E) ⟶ Spec (.of E)) (t : Spec (.of F) ⟶ Spec (.of F))
    (hs : ∀ (A : FiniteEtale X) (u : (fiber x).obj A),
      (fiberObjEquivHom x A (a.asIso.hom.app A u)).left =
        s ≫ (fiberObjEquivHom x A u).left)
    (ht : ∀ (A : FiniteEtale X) (v : (fiber y).obj A),
      (fiberObjEquivHom y A (b.asIso.hom.app A v)).left =
        t ≫ (fiberObjEquivHom y A v).left)
    (hcomm : i ≫ s = t ≫ i) :
    (extendFiberIso x y i h).symm.conjAut b = a := by
  let e := extendFiberIso x y i h
  have he : e.hom ≫ b.asIso.hom = a.asIso.hom ≫ e.hom := by
    ext A u
    apply (fiberObjEquivHom y A).injective
    apply Over.OverMorphism.ext
    change (fiberObjEquivHom y A (b.asIso.hom.app A (e.hom.app A u))).left =
      (fiberObjEquivHom y A (e.hom.app A (a.asIso.hom.app A u))).left
    unfold e
    rw [ht, extendFiberIso_point, extendFiberIso_point, hs, ← Category.assoc,
      ← Category.assoc, hcomm]
  apply Aut.ext
  apply Iso.ext
  rw [Iso.conjAut_hom, Iso.conj_apply_asHom]
  change e.hom ≫ b.asIso.hom ≫ e.inv = a.asIso.hom
  rw [← Category.assoc, he, Category.assoc, e.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.FiniteEtale
