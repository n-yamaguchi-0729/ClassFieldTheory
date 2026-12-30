/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePull

/-! # A class on a punctured étale neighbourhood

A class on the open complement in an ambient test object determines
a punctured germ on that test scheme. Equality with a pulled-back
germ can be detected by an ordinary restriction in the ambient site. -/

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

variable {P : X.Etale} {D E L : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

/-- The germ of a class on the complement of the point closure in the chart. -/
def chartGerm (y : P.left) (n : ℕ) :
    cohomology (openTest P (awayPoint y)) F n →+ Germ G y n :=
  (germ G y (U := ⊤) trivial n).comp ((chartEquiv t (⊤ ⊓ awayPoint y) n).toAddMonoidHom.comp
    (res F (inside inf_le_right) n))

theorem chartGerm_apply (k : y ∈ D) (b : cohomology (openTest P (awayPoint y)) F n) :
    chartGerm t y n b = germ G y k n
      (chartEquiv t (D ⊓ awayPoint y) n (res F (inside inf_le_right) n b)) := by
  have e := germ_res k (le_top : D ≤ ⊤)
    (chartEquiv t (⊤ ⊓ awayPoint y) n (res F (inside inf_le_right) n b))
  rw [← chartEquiv_res, res_comp, inside_comp] at e
  exact e.symm

variable (c : PointExcision (schemeMap P) x y)

theorem germPull_of_chart (h : x ∈ U) (g : P ⟶ testObj U)
    (a : OpenH F (U ⊓ awayPoint x) n) :
    germPull t c n (germ F x h n a) =
      chartGerm t y n (res F (toOpen P (c.outside g)) n a) := by
  have k := chart_mem c h
  rw [germPull_germ_of_le t c h k le_rfl, chartGerm_apply t k, chartPull_apply, res_comp,
    testObj_hom_ext (inside inf_le_right ≫ toOpen P (c.outside g))
      (toOpen P (chart_puncture c le_rfl))]

theorem chartGerm_eq_germPull (h : x ∈ U) (a : OpenH F (U ⊓ awayPoint x) n)
    (b : cohomology (openTest P (awayPoint y)) F n)
    (e : chartGerm t y n b = germPull t c n (germ F x h n a)) :
    ∃ (D : P.left.Opens) (_ : y ∈ D) (i : D ≤ P.hom ⁻¹ᵁ U),
      res F (inside (U := P) (inf_le_right : D ⊓ awayPoint y ≤ awayPoint y)) n b =
        res F (toOpen P (chart_puncture c i)) n a := by
  have k := chart_mem c h
  rw [chartGerm_apply t k, germPull_germ_of_le t c h k le_rfl, ← sub_eq_zero,
    ← map_sub, germ_eq_zero_iff] at e
  obtain ⟨D, hy, i, hd⟩ := e
  rw [map_sub, sub_eq_zero, ← chartEquiv_res, res_comp, inside_comp,
    ← chartPull_restrict t (chart_puncture c i) _ (inf_le_inf_right _ i), chartPull_apply] at hd
  exact ⟨D, hy, i, (chartEquiv t (D ⊓ awayPoint y) n).injective hd⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
