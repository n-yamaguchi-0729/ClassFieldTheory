/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceCohomology

/-! # Extension by zero of support objects on an étale slice

We use the composite test object itself as the ambient representative.
This gives natural comparison maps of short exact sequences and
allows comparison of the corresponding connecting morphisms. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

variable {X : Scheme.{u}} (P : X.Etale) {U V U' V' : P.left.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

local notation "C" => smallEtaleCompose P.hom
local notation "L" => extendFromTest P
local notation "J" => P.left.smallNisnevichTopology
local notation "K" => X.smallNisnevichTopology

/-- The comparison from the extension by zero of a support object. -/
def extendTestPairHom (f : V ⟶ U) :
    (L).obj (pair (J) f) ⟶ pair (K) ((C).map f) :=
  inv (cokernelComparison ((free (J)).map f) (L)) ≫
    cokernel.map _ _ (extendFromTestFreeHom P V) (extendFromTestFreeHom P U)
      (extendFromTestFreeHom_natural P f).symm

theorem extendTestPairHom_quotient (f : V ⟶ U) :
    (L).map (quotient (J) f) ≫ extendTestPairHom P f =
      extendFromTestFreeHom P U ≫ quotient (K) ((C).map f) := by
  unfold extendTestPairHom quotient
  rw [← π_comp_cokernelComparison, Category.assoc, IsIso.hom_inv_id_assoc]
  exact cokernel.π_desc _ _ _

theorem extendTestPairHom_natural (f : V ⟶ U) (g : V' ⟶ U')
    (i : V ⟶ V') (j : U ⟶ U') (e : i ≫ g = f ≫ j)
    (e' : (C).map i ≫ (C).map g = (C).map f ≫ (C).map j) :
    (L).map (pairMap (J) f g i j e) ≫ extendTestPairHom P g =
      extendTestPairHom P f ≫ pairMap (K) ((C).map f) ((C).map g) ((C).map i) ((C).map j) e' := by
  rw [← cancel_epi ((L).map (quotient (J) f)), ← Category.assoc, ← Functor.map_comp,
    quotient_pairMap, Functor.map_comp, Category.assoc, extendTestPairHom_quotient,
    ← Category.assoc, extendFromTestFreeHom_natural, Category.assoc,
    ← Category.assoc _ (extendTestPairHom P f), extendTestPairHom_quotient,
    Category.assoc, quotient_pairMap]

/-- Comparison of the exact sequences representing the two localization boundaries. -/
def extendPairComplexMap (f : V ⟶ U) :
    (pairComplex (J) f).map (L) ⟶ pairComplex (K) ((C).map f) :=
  ShortComplex.homMk (extendFromTestFreeHom P V) (extendFromTestFreeHom P U)
    (extendTestPairHom P f) (extendFromTestFreeHom_natural P f).symm
    (extendTestPairHom_quotient P f).symm

end AlgebraicGeometry.Scheme.Nisnevich
