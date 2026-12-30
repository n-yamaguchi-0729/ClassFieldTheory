/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BinaryCech
public import Nyll.SchemeTheory.Nisnevich.OpenCoefficients
public import Nyll.SchemeTheory.Nisnevich.GenericSections

/-! # Change of coefficients for two-open Čech classes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U A B : X.Opens}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G)

theorem relMap_relSectionBoundary (h : A ≤ U) (s : F.obj.obj (op (testObj A))) :
    relMap t h 1 (relSectionBoundary F h s) =
      relSectionBoundary G h (t.hom.app (op (testObj A)) s) := by
  let b := (cohomologyZeroEquiv (testObj A) F).symm s
  have he : openMap t A 0 b =
      (cohomologyZeroEquiv (testObj A) G).symm (t.hom.app (op (testObj A)) s) :=
    (cohomologyZeroEquiv (testObj A) G).eq_symm_apply.mpr
      ((cohomologyZeroEquiv_natural t (testObj A) b).trans
        (congrArg (t.hom.app (op (testObj A)))
          ((cohomologyZeroEquiv (testObj A) F).apply_symm_apply s)))
  exact (relMap_relBoundary t h b).trans (congrArg (relBoundary G h 0) he)

variable (h : A ≤ U) (k : B ≤ U) (w : U ≤ A ⊔ B)

theorem relMap_binaryCechSupport (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    relMap t h 1 (binaryCechSupport h k w F s) =
      binaryCechSupport h k w G (t.hom.app (op (testObj (A ⊓ B))) s) := by
  apply (binaryCech_bijective h k w G).injective
  rw [← relMap_relRes, binaryCechSupport_res_right, binaryCechSupport_res_right,
    relMap_relSectionBoundary]

theorem openMap_binaryCech (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    openMap t U 1 (binaryCech h k w F s) =
      binaryCech h k w G (t.hom.app (op (testObj (A ⊓ B))) s) := by
  rw [binaryCech, binaryCech, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    openMap_relForget, relMap_binaryCechSupport]

end AlgebraicGeometry.Scheme.Nisnevich
