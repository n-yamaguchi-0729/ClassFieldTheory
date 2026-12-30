/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Site
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! # Reduction on the Nisnevich site along a closed subscheme

On an étale test scheme `V` the functions on the closed fibre are
global sections of its scheme-theoretic pullback. This also retains
the nonreduced structure of a modulus. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

/-- The scheme underlying an étale object. -/
abbrev underlying (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.forget X

/-- Restriction of test objects to the closed subscheme. -/
abbrev closedFibre (I : X.IdealSheafData) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.pullback I.subschemeι ⋙ Over.forget _

/-- The closed immersion on each test object. -/
def closedι (I : X.IdealSheafData) : closedFibre I ⟶ underlying X where
  app V := pullback.fst V.hom I.subschemeι
  naturality _ _ _ := pullback.lift_fst _ _ _

theorem mono_closedι (I : X.IdealSheafData) (V : X.Etale) :
    Mono ((closedι I).app V) :=
  inferInstanceAs (Mono (pullback.fst V.hom I.subschemeι))

/-- Inclusion of the two closed fibres on a test scheme. -/
def shrinkAt (h : I ≤ J) (V : X.Etale) :
    (closedFibre J).obj V ⟶ (closedFibre I).obj V := by
  change pullback V.hom J.subschemeι ⟶ pullback V.hom I.subschemeι
  exact pullback.lift (pullback.fst V.hom J.subschemeι)
      (pullback.snd V.hom J.subschemeι ≫ IdealSheafData.inclusion h)
      (by rw [Category.assoc, IdealSheafData.inclusion_subschemeι, pullback.condition])

theorem shrinkAt_closedι (h : I ≤ J) (V : X.Etale) :
    shrinkAt h V ≫ (closedι I).app V = (closedι J).app V :=
  pullback.lift_fst _ _ _

/-- A larger ideal cuts out a smaller closed subscheme. -/
def shrink (h : I ≤ J) : closedFibre J ⟶ closedFibre I where
  app V := shrinkAt h V
  naturality V W f := by
    have := mono_closedι I W
    apply (cancel_mono ((closedι I).app W)).mp
    rw [Category.assoc, shrinkAt_closedι h W, Category.assoc,
      (closedι I).naturality, ← Category.assoc, shrinkAt_closedι h V]
    exact (closedι J).naturality f

theorem shrink_closedι (h : I ≤ J) : shrink h ≫ closedι I = closedι J := by
  apply NatTrans.ext
  funext V
  exact shrinkAt_closedι h V

theorem shrink_id (I : X.IdealSheafData) : shrink (le_refl I) = 𝟙 (closedFibre I) := by
  apply NatTrans.ext
  funext V
  have := mono_closedι I V
  rw [← cancel_mono ((closedι I).app V), NatTrans.id_app, Category.id_comp]
  exact NatTrans.congr_app (shrink_closedι (le_refl I)) V

theorem shrink_comp (h : I ≤ J) (g : J ≤ L) : shrink (h.trans g) = shrink g ≫ shrink h := by
  apply NatTrans.ext
  funext V
  have := mono_closedι I V
  rw [← cancel_mono ((closedι I).app V), NatTrans.comp_app, Category.assoc]
  change shrinkAt (h.trans g) V ≫ _ = shrinkAt g V ≫ shrinkAt h V ≫ _
  rw [shrinkAt_closedι, shrinkAt_closedι, shrinkAt_closedι]

end AlgebraicGeometry.Scheme.Nisnevich
