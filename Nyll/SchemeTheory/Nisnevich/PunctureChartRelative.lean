/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePull
public import Nyll.SchemeTheory.Nisnevich.SliceCech

/-! # Pullback of a relative class to a chart

After identifying the coefficients, pullback of a class supported
off a smaller open commutes with restriction of the pair, forgetting
supports and the boundary of sections. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {P : X.Etale} {D E L H : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

/-- Pull a class with supports to a chart with identified coefficients. -/
def chartRelative (h : E ≤ D) (k : B ≤ U) (i : E ≤ P.hom ⁻¹ᵁ B)
    (j : D ≤ P.hom ⁻¹ᵁ U) (n : ℕ) : RelH F k n →+ RelH G h n :=
  (relMap t.hom h n).comp (testRelativePull P h k i j F n)

theorem chartRelative_res
    (h : E ≤ D) (k : B ≤ U) (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U)
    (r : L ≤ H) (s : A ≤ V) (p : L ≤ P.hom ⁻¹ᵁ A) (q : H ≤ P.hom ⁻¹ᵁ V)
    (m : L ≤ E) (u : H ≤ D) (l : A ≤ B) (o : V ≤ U) (a : RelH F k n) :
    chartRelative t r s p q n (relRes F s k l o n a) =
      relRes G r h m u n (chartRelative t h k i j n a) :=
  (congrArg (relMap t.hom r n)
    (testRelativePull_res P h k i j r s p q m u l o a)).trans
    (relMap_relRes t.hom r h m u _)

theorem chartRelative_forget (h : E ≤ D) (k : B ≤ U)
    (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U) (a : RelH F k n) :
    relForget G h n (chartRelative t h k i j n a) = chartPull t j n (relForget F k n a) :=
  (openMap_relForget t.hom h _).symm.trans
    (congrArg (openMap t.hom D n) (testRelativePull_forget P h k i j a).symm)

theorem chartRelative_section (h : E ≤ D) (k : B ≤ U)
    (i : E ≤ P.hom ⁻¹ᵁ B) (j : D ≤ P.hom ⁻¹ᵁ U) (s : F.obj.obj (op (testObj B))) :
    chartRelative t h k i j 1 (relSectionBoundary F k s) =
      relSectionBoundary G h (t.hom.hom.app (op (testObj E)) (F.obj.map (toOpen P i).op s)) :=
  (congrArg (relMap t.hom h 1) (testRelativePull_sectionBoundary P h k i j s)).trans
    (relMap_relSectionBoundary t.hom h _)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
