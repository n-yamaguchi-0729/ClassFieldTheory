/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceSection
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportTestOpen

/-! # Restriction of cohomology on opens of a test object

Compare cohomology and cohomology with supports computed in the
ambient site with their versions on the test scheme itself. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

variable {X : Scheme.{u}} (P : X.Etale) {U V W A B : P.left.Opens}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

local notation "C" => smallEtaleCompose P.hom
local notation "R" => Functor.obj (restrictSheaf P) F

/-- Cohomology of an open of the test object in its own site. -/
def sliceOpen (U : P.left.Opens) (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : cohomology (openTest P U) F n ≃+ OpenH ((restrictSheaf P).obj F) U n :=
  sliceCohomologyEquiv P (testObj U) F n

/-- Supported cohomology of a pair of opens of the test object in its own site. -/
def sliceRelative (h : A ≤ U) (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : supported (inside (U := P) h) F n →+ RelH ((restrictSheaf P).obj F) h n :=
  sliceSupport P (testMap h) F n

theorem sliceOpen_res (i : U ≤ V) (a : cohomology (openTest P V) F n) :
    sliceOpen P U F n (res F (inside i) n a) = openRes (R) i n (sliceOpen P V F n a) :=
  sliceCohomologyEquiv_res P (testMap i) a

theorem sliceRelative_forget (h : A ≤ U) (a : supported (inside (U := P) h) F n) :
    sliceOpen P U F n (forgetSupport F (inside h) n a) =
      relForget (R) h n (sliceRelative P h F n a) :=
  sliceSupport_forget P (testMap h) a

theorem sliceRelative_res (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V)
    (e : inside (U := P) i ≫ inside k = inside h ≫ inside j)
    (a : supported (inside (U := P) k) F n) :
    sliceRelative P h F n (supportMap F (inside h) (inside k) (inside i) (inside j) e n a) =
      relRes (R) h k i j n (sliceRelative P k F n a) :=
  sliceSupport_map P (testMap h) (testMap k) (testMap i) (testMap j)
    (by rw [testMap_comp, testMap_comp]) e a

theorem sliceRelative_sectionBoundary (h : A ≤ U) (s : F.obj.obj (op (openTest P A))) :
    sliceRelative P h F 1 (supportSectionBoundary F (inside h) s) =
      relSectionBoundary (R) h s := by
  let : Mono ((C).map (testMap h)) := inside_mono h
  exact sliceSupport_sectionBoundary P (testMap h) s

end AlgebraicGeometry.Scheme.Nisnevich
