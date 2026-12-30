/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import StacksFrontier.CategoryTheory.Sites.CechNerveHomology

/-! # Free representables for cohomology with supports

On the small Nisnevich site the universe of coefficients is one level
larger than the universe of arrows. The lifted Yoneda presheaf gives a
free abelian sheaf in this universe, representing evaluation. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}]

variable (J) in
/-- The free abelian sheaf represented by a test object. -/
abbrev free : C ⥤ Sheaf J AddCommGrpCat.{u + 1} :=
  uliftYoneda.{u + 1} ⋙ Presheaf.freeAbelianSheaf J

theorem mono_free_map (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u + 1}]
    {U V : C} (f : U ⟶ V) [Mono f] : Mono ((free J).map f) := by
  have h : Mono (uliftYoneda.{u + 1}.map f) := inferInstance
  have : Mono (Presheaf.freeAbelian.map (uliftYoneda.{u + 1}.map f)) := by
    have : ∀ T : Cᵒᵖ, Mono ((Presheaf.freeAbelian.map (uliftYoneda.{u + 1}.map f)).app T) :=
      fun T => inferInstanceAs (Mono (AddCommGrpCat.free.map
        ((uliftYoneda.{u + 1}.map f).app T)))
    exact NatTrans.mono_of_mono_app _
  exact inferInstanceAs (Mono ((presheafToSheaf J AddCommGrpCat.{u + 1}).map
    (Presheaf.freeAbelian.map (uliftYoneda.{u + 1}.map f))))

/-- The additive Yoneda equivalence, including sheafification. -/
def sections (U : C) (F : Sheaf J AddCommGrpCat.{u + 1}) :
    ((free J).obj U ⟶ F) ≃+ F.obj.obj (op U) where
  toEquiv := ((Presheaf.freeAbelianSheafAdj J).homEquiv _ _).trans uliftYonedaEquiv.{u + 1}
  map_add' a b := by
    let P := Presheaf.freeAbelian.obj (uliftYoneda.{u + 1}.obj U)
    let i := ((sheafificationAdjunction J AddCommGrpCat.{u + 1}).unit.app P).app (op U)
    let s := i (FreeAddCommGroup.of (ULift.up (𝟙 U)))
    change (a + b).hom.app (op U) s = a.hom.app (op U) s + b.hom.app (op U) s
    rfl

variable {U V : C} {F G : Sheaf J AddCommGrpCat.{u + 1}}

theorem sections_comp (a : (free J).obj U ⟶ F) (g : F ⟶ G) :
    sections U G (a ≫ g) = g.hom.app (op U) (sections U F a) := by
  change uliftYonedaEquiv.{u + 1} ((Presheaf.freeAbelianSheafAdj J).homEquiv _ _ (a ≫ g)) = _
  rw [Adjunction.homEquiv_naturality_right]
  exact uliftYonedaEquiv_comp.{u + 1} _ _

theorem sections_map (f : U ⟶ V) (a : (free J).obj V ⟶ F) :
    sections U F ((free J).map f ≫ a) = F.obj.map f.op (sections V F a) := by
  change uliftYonedaEquiv.{u + 1} ((Presheaf.freeAbelianSheafAdj J).homEquiv _ _
    ((Presheaf.freeAbelianSheaf J).map (uliftYoneda.{u + 1}.map f) ≫ a)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality.{u + 1} _ f.op).symm

variable (J) in
/-- The free sheaf at a terminal object is the constant integer sheaf. -/
def terminalIso {T : C} (hT : IsTerminal T) :
    (free J).obj T ≅
      (constantSheaf J AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) := by
  let E : Sheaf J AddCommGrpCat.{u + 1} ⥤ Type (u + 1) :=
    sheafToPresheaf J AddCommGrpCat.{u + 1} ⋙
      (evaluation _ _).obj (op T) ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}
  let e : E.CorepresentableBy ((free J).obj T) :=
    { homEquiv := (sections T _).toEquiv
      homEquiv_comp := fun g a => sections_comp a g }
  let e' : E.CorepresentableBy
      ((constantSheaf J AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) :=
    { homEquiv := fun {F} =>
        ((constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv _ F).trans
          (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
      homEquiv_comp := by
        intro F G g a
        change AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv _ G (a ≫ g)) = _
        rw [Adjunction.homEquiv_naturality_right]
        rfl }
  exact e.uniqueUpToIso e'

end CategoryTheory.Sheaf.Support
