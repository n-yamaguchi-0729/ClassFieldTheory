/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceOpen
public import Nyll.SchemeTheory.Nisnevich.DivisorGenericValue

/-! # Pullback of localization sequences to an étale chart

A map of pairs from the chart to the base induces pullbacks to
cohomology of the chart with the restricted coefficients. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} (P : X.Etale) {U V W A B : X.Opens}
    {D E L H K : P.left.Opens} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {n : ℕ}

local notation "R" => Functor.obj (restrictSheaf P) F

/-- Pull back from an open of the base to one of the chart. -/
def testOpenPull (i : D ≤ P.hom ⁻¹ᵁ U)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    OpenH F U n →+ OpenH ((restrictSheaf P).obj F) D n :=
  (sliceOpen P D F n).toAddMonoidHom.comp (res F (toOpen P i) n)

/-- Pull back with supports along the map of pairs. -/
def testRelativePull (h : E ≤ D) (k : B ≤ U) (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    RelH F k n →+ RelH ((restrictSheaf P).obj F) h n :=
  (sliceRelative P h F n).comp
    (supportMap F (inside h) (testMap k) (toOpen P i) (toOpen P j) (testObj_hom_ext _ _) n)

theorem testOpenPull_apply (i : D ≤ P.hom ⁻¹ᵁ U) (a : OpenH F U n) :
    testOpenPull P i F n a = sliceOpen P D F n (res F (toOpen P i) n a) := rfl

theorem testOpenPull_res (i : D ≤ P.hom ⁻¹ᵁ U) (j : E ≤ P.hom ⁻¹ᵁ V)
    (k : D ≤ E) (l : U ≤ V) (a : OpenH F V n) :
    testOpenPull P i F n (openRes F l n a) = openRes (R) k n (testOpenPull P j F n a) := by
  rw [testOpenPull_apply, testOpenPull_apply, ← sliceOpen_res, openRes, res_comp, res_comp,
    testObj_hom_ext (toOpen P i ≫ testMap l) (inside k ≫ toOpen P j)]

theorem testRelativePull_forget (h : E ≤ D) (k : B ≤ U)
    (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U) (a : RelH F k n) :
    testOpenPull P j F n (relForget F k n a) =
      relForget (R) h n (testRelativePull P h k i j F n a) :=
  (congrArg (sliceOpen P D F n) (forgetSupport_map (F := F) (n := n)
    (inside h) (testMap k) (toOpen P i) (toOpen P j) (testObj_hom_ext _ _) a).symm).trans
    (sliceRelative_forget P h _)

theorem testRelativePull_sectionBoundary (h : E ≤ D) (k : B ≤ U)
    (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U) (s : F.obj.obj (op (testObj B))) :
    testRelativePull P h k i j F 1 (relSectionBoundary F k s) =
      relSectionBoundary (R) h (F.obj.map (toOpen P i).op s) :=
  (congrArg (sliceRelative P h F 1) (supportSectionBoundary_natural
    (inside h) (testMap k) (toOpen P i) (toOpen P j) (testObj_hom_ext _ _) s).symm).trans
    (sliceRelative_sectionBoundary P h _)

end AlgebraicGeometry.Scheme.Nisnevich
