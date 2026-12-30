/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureChartBoundary

/-! # Descent of the localization boundary

In positive degree a cohomology class becomes zero on a sufficiently
small distinguished étale neighbourhood. If the punctured-germ groups
are unchanged on these neighbourhoods, excision then makes the
punctured-germ boundary an isomorphism. -/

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

variable [IsLocallyNoetherian X] [IsNormal X]

theorem exists_test_boundary (h : x ∈ U) (a : ClosureH F x U (n + 1)) :
    ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left)
      (g : P ⟶ testObj U) (y : P.left) (c : PointExcision (schemeMap P) x y)
      (b : cohomology (openTest P (awayPoint y)) F n),
        connecting F (openInclusion P (awayPoint y)) n b = onClosure F c g (n + 1) a := by
  obtain ⟨P, hI, hN, g, y, c, he⟩ := exists_pointExcision h (closureForget F x U (n + 1) a)
  refine ⟨P, hI, hN, g, y, c, ?_⟩
  apply (forgetSupport_eq_zero_iff _ _).mp
  exact (forgetSupport_map (F := F) (n := n + 1) (openInclusion P (awayPoint y))
    (testMap inf_le_left) (toOpen P (c.outside g)) g (testObj_hom_ext _ _) a).trans he

theorem germBoundary_bijective_of_charts
    (h : ∀ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left)
      (y : P.left) (c : PointExcision (schemeMap P) x y),
      ∃ (G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1})
        (t : (restrictSheaf P).obj F ≅ G), Function.Bijective (germPull t c (n + 1))) :
    Function.Bijective (germBoundary F x (n + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro d hd
    obtain ⟨U, hu, a, rfl⟩ := (germBoundary_eq_zero_iff d).mp hd
    obtain ⟨P, hI, hN, g, y, c, he⟩ := exists_pointExcision hu a
    obtain ⟨G, t, ht⟩ := h P hI hN y c
    apply ht.injective
    rw [map_zero]
    exact germPull_eq_zero_of_res t c hu g a he
  · intro z
    obtain ⟨U, hu, a, rfl⟩ := exists_pointClass z
    obtain ⟨P, hI, hN, g, y, c, b, hb⟩ := exists_test_boundary hu a
    obtain ⟨G, t, ht⟩ := h P hI hN y c
    obtain ⟨d, hd⟩ := ht.surjective (chartGerm t y (n + 1) b)
    exact ⟨d, germBoundary_of_chart t c hu g a b hb d hd⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
