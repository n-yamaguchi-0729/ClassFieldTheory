/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenRestriction
public import Nyll.SchemeTheory.Nisnevich.ClosedFibre

/-! # Closed fibres under restriction of the small Nisnevich site

Pulling the ideal back to the test scheme controls the whole schematic
fibre on each further test scheme, including the nilpotent structure.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}}

private theorem subschemeCongr_ι {I J : X.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
  subst J
  exact Category.id_comp _

variable (P : X.Etale) (I : X.IdealSheafData)

local notation "C" => smallEtaleCompose P.hom

/-- A closed fibre after restricting the ideal is the original closed
fibre of the composite test morphism. -/
def restrictClosedFibreAt (V : P.left.Etale) :
    (closedFibre (I.comap P.hom)).obj V ≅ (closedFibre I).obj ((C).obj V) :=
  ((I.comap P.hom).comapIso V.hom).symm ≪≫
    eqToIso (congrArg IdealSheafData.subscheme (I.comap_comp V.hom P.hom).symm) ≪≫
      I.comapIso (V.hom ≫ P.hom)

theorem restrictClosedFibreAt_ι (V : P.left.Etale) :
    (restrictClosedFibreAt P I V).hom ≫ (closedι I).app ((C).obj V) =
      (closedι (I.comap P.hom)).app V := by
  change (_ ≫ _ ≫ (I.comapIso (V.hom ≫ P.hom)).hom) ≫
    pullback.fst (V.hom ≫ P.hom) I.subschemeι =
      pullback.fst V.hom (I.comap P.hom).subschemeι
  rw [Category.assoc, Category.assoc, IdealSheafData.comapIso_hom_fst,
    subschemeCongr_ι (I.comap_comp V.hom P.hom).symm]
  exact IdealSheafData.comapIso_inv_subschemeι _ _

/-- The comparison of closed fibres is natural in every test object. -/
def restrictClosedFibreIso :
    closedFibre (I.comap P.hom) ≅ (C) ⋙ closedFibre I :=
  NatIso.ofComponents (restrictClosedFibreAt P I) (by
    intro V W f
    have := mono_closedι I ((C).obj W)
    apply (cancel_mono ((closedι I).app ((C).obj W))).mp
    rw [Category.assoc, restrictClosedFibreAt_ι, Category.assoc,
      Functor.comp_map (C) (closedFibre I) f]
    exact ((closedι (I.comap P.hom)).naturality f).trans <|
      (congrArg (· ≫ f.left) (restrictClosedFibreAt_ι P I V).symm).trans <|
        (Category.assoc _ _ f.left).trans <|
          congrArg ((restrictClosedFibreAt P I V).hom ≫ ·)
            ((closedι I).naturality ((C).map f)).symm)

theorem restrictClosedFibreIso_ι :
    (restrictClosedFibreIso P I).hom ≫ Functor.whiskerLeft (C) (closedι I) =
      closedι (I.comap P.hom) := by
  apply NatTrans.ext
  exact funext (restrictClosedFibreAt_ι P I)

variable {I} {J : X.IdealSheafData}

/-- Changing the ideal commutes with the fibre comparison. -/
theorem restrictClosedFibreIso_shrink (h : I ≤ J) :
    (restrictClosedFibreIso P J).hom ≫ Functor.whiskerLeft (C) (shrink h) =
      shrink (IdealSheafData.comap_mono P.hom h) ≫ (restrictClosedFibreIso P I).hom := by
  apply NatTrans.ext
  funext V
  have := mono_closedι I ((C).obj V)
  apply (cancel_mono ((closedι I).app ((C).obj V))).mp
  change ((restrictClosedFibreAt P J V).hom ≫ shrinkAt h ((C).obj V)) ≫ _ =
    (shrinkAt (IdealSheafData.comap_mono P.hom h) V ≫ (restrictClosedFibreAt P I V).hom) ≫ _
  rw [Category.assoc, shrinkAt_closedι, restrictClosedFibreAt_ι, Category.assoc,
    restrictClosedFibreAt_ι]
  exact (shrinkAt_closedι (IdealSheafData.comap_mono P.hom h) V).symm

end AlgebraicGeometry.Scheme.Nisnevich
