/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedFibre
public import Nyll.SchemeTheory.Nisnevich.Cohomology

/-! # Nisnevich coefficients from functors on rings

A ring functor is applied to sections on the test schemes, followed by
abelian sheafification. Both the section functor and the family of test
schemes can be varied. This gives genuine restriction and reduction maps. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

/-- The Nisnevich abelian sheaf functor obtained by applying
coefficients to the global sections on a family of test schemes. -/
def coefficients (X : Scheme.{u}) :
    (CommRingCat.{u} ⥤ AddCommGrpCat.{u}) ⥤
      (X.Etale ⥤ Scheme.{u})ᵒᵖ ⥤ Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  (Functor.whiskeringLeft _ _ _).obj Scheme.Γ ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
    Functor.whiskeringRight X.Etaleᵒᵖ Scheme.{u}ᵒᵖ AddCommGrpCat.{u + 1} ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.opHom X.Etale Scheme.{u}) ⋙
    (Functor.whiskeringRight _ _ _).obj (presheafToSheaf _ _)

variable {X : Scheme.{u}} {I J : X.IdealSheafData}
    (A : CommRingCat.{u} ⥤ AddCommGrpCat.{u})

/-- Coefficients in the structure sheaf. -/
abbrev absolute (X : Scheme.{u}) :=
  ((coefficients X).obj A).obj (op (underlying X))

/-- Coefficients on the closed subscheme, evaluated on its pullbacks
to the objects of the ambient small Nisnevich site. -/
abbrev onClosed (I : X.IdealSheafData) :=
  ((coefficients X).obj A).obj (op (closedFibre I))

/-- Restrict the sections to the closed subscheme. -/
def reduce (I : X.IdealSheafData) : absolute A X ⟶ onClosed A I :=
  ((coefficients X).obj A).map (closedι I).op

/-- Reduction to a smaller closed subscheme. -/
def reduceFurther (h : I ≤ J) : onClosed A I ⟶ onClosed A J :=
  ((coefficients X).obj A).map (shrink h).op

theorem reduce_comp (h : I ≤ J) : reduce A I ≫ reduceFurther A h = reduce A J := by
  unfold reduce reduceFurther
  rw [← Functor.map_comp, ← op_comp, shrink_closedι]

end AlgebraicGeometry.Scheme.Nisnevich
