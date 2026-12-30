/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary
public import Nyll.SchemeTheory.Nisnevich.OpenSequence

/-! # The degree-one class of a two-open Čech cocycle

First apply the boundary on the second open, then use excision to
get a class supported off the first open. Forgetting the support
produces a cohomology class on the union. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V A B D E : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem relSectionBoundary_res (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V)
    (s : F.obj.obj (op (testObj B))) :
    relSectionBoundary F h (F.obj.map (testMap i).op s) =
      relRes F h k i j 1 (relSectionBoundary F k s) :=
  supportSectionBoundary_natural (testMap h) (testMap k) (testMap i) (testMap j)
    (by rw [testMap_comp, testMap_comp]) s

variable (h : A ≤ U) (k : B ≤ U) (w : U ≤ A ⊔ B)

include w in
theorem binaryCech_bijective (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (relRes F (inf_le_right : A ⊓ B ≤ B) h inf_le_left k 1) :=
  relRes_bijective_of_excision _ _ _ _ (inf_comm _ _).le (w.trans (sup_comm _ _).le) F 1

/-- The supported class of the cocycle on the overlap. -/
def binaryCechSupport (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    F.obj.obj (op (testObj (A ⊓ B))) →+ RelH F h 1 :=
  (AddEquiv.ofBijective _ (binaryCech_bijective h k w F)).symm.toAddMonoidHom.comp
    (relSectionBoundary F inf_le_right)

theorem binaryCechSupport_res_right (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    relRes F inf_le_right h inf_le_left k 1 (binaryCechSupport h k w F s) =
      relSectionBoundary F (inf_le_right : A ⊓ B ≤ B) s :=
  (AddEquiv.ofBijective _ (binaryCech_bijective h k w F)).apply_symm_apply _

/-- The degree-one Čech class of a section on the overlap. -/
def binaryCech (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    F.obj.obj (op (testObj (A ⊓ B))) →+ OpenH F U 1 :=
  (relForget F h 1).comp (binaryCechSupport h k w F)

variable (d : D ≤ V) (e : E ≤ V) (v : V ≤ D ⊔ E)

theorem binaryCechSupport_res (i : D ≤ A) (j : E ≤ B) (l : V ≤ U)
    (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    relRes F d h i l 1 (binaryCechSupport h k w F s) =
      binaryCechSupport d e v F (F.obj.map (testMap (inf_le_inf i j)).op s) := by
  apply (binaryCech_bijective d e v F).injective
  rw [binaryCechSupport_res_right, relSectionBoundary_res inf_le_right inf_le_right _ j,
    ← binaryCechSupport_res_right h k w, relRes_comp, relRes_comp]

theorem binaryCech_res (i : D ≤ A) (j : E ≤ B) (l : V ≤ U)
    (s : F.obj.obj (op (testObj (A ⊓ B)))) :
    openRes F l 1 (binaryCech h k w F s) =
      binaryCech d e v F (F.obj.map (testMap (inf_le_inf i j)).op s) := by
  rw [binaryCech, binaryCech, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    ← relForget_res d h i, binaryCechSupport_res h k w d e v i j]

end AlgebraicGeometry.Scheme.Nisnevich
