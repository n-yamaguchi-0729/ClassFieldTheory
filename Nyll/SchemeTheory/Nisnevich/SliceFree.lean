/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FreeYoneda
public import Nyll.SchemeTheory.Nisnevich.SliceAdjunction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic

/-! # Extension by zero of the free abelian sheaf of a test scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} (P : X.Etale) {U V : P.left.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- The extended free sheaf represents evaluation on the composite étale object. -/
def extendSectionEquiv (U : P.left.Etale)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    ((extendFromTest P).obj ((free P.left.smallNisnevichTopology).obj U) ⟶ F) ≃
      F.obj.obj (op ((smallEtaleCompose P.hom).obj U)) :=
  ((extendFromTestAdj P).homEquiv _ F).trans
    (sections U ((restrictSheaf P).obj F)).toEquiv

theorem extendSectionEquiv_comp
    (a : (extendFromTest P).obj ((free P.left.smallNisnevichTopology).obj U) ⟶ F) (t : F ⟶ G) :
    extendSectionEquiv P U G (a ≫ t) =
      t.hom.app (op ((smallEtaleCompose P.hom).obj U)) (extendSectionEquiv P U F a) := by
  change sections _ _ ((extendFromTestAdj P).homEquiv _ _ (a ≫ t)) = _
  rw [Adjunction.homEquiv_naturality_right, sections_comp]
  rfl

theorem extendSectionEquiv_map (g : V ⟶ U)
    (a : (extendFromTest P).obj ((free P.left.smallNisnevichTopology).obj U) ⟶ F) :
    extendSectionEquiv P V F
        ((extendFromTest P).map ((free P.left.smallNisnevichTopology).map g) ≫ a) =
      F.obj.map ((smallEtaleCompose P.hom).map g).op (extendSectionEquiv P U F a) := by
  change sections _ _ ((extendFromTestAdj P).homEquiv _ _ (_ ≫ a)) = _
  rw [Adjunction.homEquiv_naturality_left, sections_map]
  rfl

/-- The morphism comparing the two free sheaves that represent the same evaluation. -/
def extendFromTestFreeHom (U : P.left.Etale) :
    (extendFromTest P).obj ((free P.left.smallNisnevichTopology).obj U) ⟶
      (free X.smallNisnevichTopology).obj ((smallEtaleCompose P.hom).obj U) :=
  (extendSectionEquiv P U _).symm (sections _ _ (𝟙 _))

theorem extendFromTestFreeHom_sections
    (a : (free X.smallNisnevichTopology).obj ((smallEtaleCompose P.hom).obj U) ⟶ F) :
    extendSectionEquiv P U F (extendFromTestFreeHom P U ≫ a) =
      sections ((smallEtaleCompose P.hom).obj U) F a := by
  rw [extendSectionEquiv_comp, extendFromTestFreeHom, Equiv.apply_symm_apply, ← sections_comp,
    Category.id_comp]

instance extendFromTestFreeHom_isIso (U : P.left.Etale) : IsIso (extendFromTestFreeHom P U) := by
  apply isIso_of_coyoneda_map_bijective
  intro F
  apply (Function.bijective_iff_existsUnique _).mpr
  intro b
  let e := sections ((smallEtaleCompose P.hom).obj U) F
  refine ⟨e.symm (extendSectionEquiv P U F b), ?_, ?_⟩
  · apply (extendSectionEquiv P U F).injective
    exact (extendFromTestFreeHom_sections P _).trans (e.apply_symm_apply _)
  · intro c hc
    apply e.eq_symm_apply.mpr
    exact (extendFromTestFreeHom_sections P c).symm.trans (congrArg (extendSectionEquiv P U F) hc)

theorem extendFromTestFreeHom_natural (g : V ⟶ U) :
    (extendFromTest P).map ((free P.left.smallNisnevichTopology).map g) ≫
        extendFromTestFreeHom P U =
      extendFromTestFreeHom P V ≫ (free X.smallNisnevichTopology).map
        ((smallEtaleCompose P.hom).map g) := by
  apply (extendSectionEquiv P V _).injective
  rw [extendSectionEquiv_map, extendFromTestFreeHom_sections, extendFromTestFreeHom,
    Equiv.apply_symm_apply, ← sections_map, Category.comp_id]

end AlgebraicGeometry.Scheme.Nisnevich
