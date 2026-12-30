/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestriction
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceSheaf
import Mathlib.CategoryTheory.Sites.Abelian

/-! # Milnor coefficients away from the modulus

On a test scheme disjoint from the modulus the relative Milnor sheaf
is canonically the absolute one. This is true in every degree since
the Milnor functor on the zero ring vanishes in every degree.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

open RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}}

/-- The closed fibre of the unit ideal is empty on each test object. -/
theorem isEmpty_closedFibre_top (V : X.Etale) :
    IsEmpty ((closedFibre (⊤ : X.IdealSheafData)).obj V) := by
  let I : X.IdealSheafData := ⊤
  refine ⟨fun x => ?_⟩
  let y := (pullback.snd V.hom I.subschemeι) x
  have hy : I.subschemeι y ∈ Set.range I.subschemeι := ⟨y, rfl⟩
  rw [I.range_subschemeι] at hy
  exact hy

/-- No Milnor sections survive on the empty closed subscheme. -/
theorem isZero_milnorOnClosed_top (X : Scheme.{u}) (n : ℕ) :
    IsZero (onClosed (symbolsFunctor n) (⊤ : X.IdealSheafData)) := by
  let D := closedFibre (⊤ : X.IdealSheafData)
  let F := milnorSections n D
  change IsZero ((presheafToSheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}).obj F)
  apply Functor.map_isZero
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext V
  have : IsEmpty (D.obj V.unop) := isEmpty_closedFibre_top _
  have : Subsingleton (K Γ(D.obj V.unop, ⊤) n) :=
    RingMilnor.subsingleton_of_subsingleton n
  have : Subsingleton (F.obj V) :=
    inferInstanceAs (Subsingleton (ULift.{u + 1} (K Γ(D.obj V.unop, ⊤) n)))
  apply AddCommGrpCat.hom_ext
  exact DFunLike.ext _ _ (fun _ => Subsingleton.elim _ _)

variable (P : X.Etale) (n : ℕ) (I : X.IdealSheafData) (h : I.comap P.hom = ⊤)

include h in
theorem isZero_restrictMilnorOnClosed :
    IsZero ((restrictSheaf P).obj (onClosed (symbolsFunctor n) I)) := by
  apply IsZero.of_iso _ (restrictOnClosedIso P (symbolsFunctor n) I)
  rw [h]
  exact isZero_milnorOnClosed_top P.left n

/-- In the interior the inclusion into the absolute sheaf is an isomorphism. -/
def interiorMilnorIso (h : I.comap P.hom = ⊤) :
    (restrictSheaf P).obj (relative (symbolsFunctor n) I) ≅
      absolute (symbolsFunctor n) P.left := by
  have hz : IsZero (onClosed (symbolsFunctor n) (I.comap P.hom)) :=
    h.symm ▸ isZero_milnorOnClosed_top P.left n
  have := kernel.ι_of_zero (hz.eq_of_tgt (reduce (symbolsFunctor n) (I.comap P.hom)) 0)
  exact restrictRelativeIso P (symbolsFunctor n) I ≪≫ asIso (kernel.ι _)

theorem interiorMilnorIso_hom :
    (interiorMilnorIso P n I h).hom =
      (restrictSheaf P).map (kernel.ι (reduce (symbolsFunctor n) I)) ≫
        (restrictAbsoluteIso P (symbolsFunctor n)).hom :=
  restrictRelativeIso_ι P (symbolsFunctor n) I

variable {I} {J : X.IdealSheafData}

/-- Changing the modulus in the complement acts as the identity on
the interior Milnor sheaf. -/
theorem interiorMilnorIso_relax (g : I ≤ J) (hJ : J.comap P.hom = ⊤) :
    (restrictSheaf P).map (relax (symbolsFunctor n) g) ≫ (interiorMilnorIso P n J hJ).hom =
      (interiorMilnorIso P n I h).hom := by
  rw [interiorMilnorIso_hom, interiorMilnorIso_hom, ← Category.assoc, ← Functor.map_comp,
    relax_ι]

/-- On any open part of the interior the comparison uses its usual
small Nisnevich site. -/
def openInteriorMilnorIso (U : X.Opens) (I : X.IdealSheafData) (h : I.comap U.ι = ⊤) :
    (openRestriction U).obj (relative (symbolsFunctor n) I) ≅
      absolute (symbolsFunctor n) U.toScheme :=
  interiorMilnorIso (testObj U) n I h

end AlgebraicGeometry.Scheme.Nisnevich
