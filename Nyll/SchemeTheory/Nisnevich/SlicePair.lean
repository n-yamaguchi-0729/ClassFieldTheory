/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceFree
public import Nyll.SchemeTheory.Nisnevich.SupportObject
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Extension by zero of the free sheaf of a pair on a slice

For a morphism of test objects over `P`, the relative object formed in
the site of `P` extends to the relative object in the ambient site.
The comparison is induced by the two canonical free-sheaf comparisons. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

open Stacks.EtaleCohomology (overSmallEtaleEquivalence)

variable {X : Scheme.{u}} (P : X.Etale) {A B : Over P}

local notation "E" => overSmallEtaleEquivalence P

/-- The free sheaf of a test object over `P` extended to the ambient site. -/
def extendFromOverFreeIso (A : Over P) :
    (extendFromTest P).obj ((free P.left.smallNisnevichTopology).obj ((E).functor.obj A)) ≅
      (free X.smallNisnevichTopology).obj A.left :=
  asIso (extendFromTestFreeHom P ((E).functor.obj A)) ≪≫
    (free X.smallNisnevichTopology).mapIso
      ((Over.forget P).mapIso ((E).unitIso.app A).symm)

theorem extendFromOverFreeIso_natural (g : A ⟶ B) :
    (extendFromTest P).map ((free P.left.smallNisnevichTopology).map ((E).functor.map g)) ≫
        (extendFromOverFreeIso P B).hom =
      (extendFromOverFreeIso P A).hom ≫ (free X.smallNisnevichTopology).map g.left := by
  let p := Over.forget P
  have he : (smallEtaleCompose P.hom).map ((E).functor.map g) ≫
      p.map (((E).unitIso.app B).symm.hom) = p.map (((E).unitIso.app A).symm.hom) ≫ g.left :=
    congrArg (fun f => p.map f) ((E).unitIso.inv.naturality g)
  unfold extendFromOverFreeIso
  simp only [Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, extendFromTestFreeHom_natural, Category.assoc, Category.assoc]
  let L := free X.smallNisnevichTopology
  exact congrArg (fun z => extendFromTestFreeHom P ((E).functor.obj A) ≫ z)
    (((L.map_comp _ _).symm.trans (congrArg (fun f => L.map f) he)).trans (L.map_comp _ _))

/-- Extension by zero commutes with the cokernel representing a support. -/
def extendFromTestPairIso (g : A ⟶ B) :
    (extendFromTest P).obj
      (pair P.left.smallNisnevichTopology ((E).functor.map g)) ≅
        pair X.smallNisnevichTopology g.left :=
  (asIso (cokernelComparison
    ((free P.left.smallNisnevichTopology).map ((E).functor.map g)) (extendFromTest P))).symm ≪≫
      cokernel.mapIso _ _ (extendFromOverFreeIso P A) (extendFromOverFreeIso P B)
        (extendFromOverFreeIso_natural P g)

end AlgebraicGeometry.Scheme.Nisnevich
