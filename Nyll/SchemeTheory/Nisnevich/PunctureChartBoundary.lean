/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureChartGerm
public import Nyll.SchemeTheory.Nisnevich.PunctureChartSupport

/-! # Comparing a boundary in a chart with one on the base

Assume a local class becomes a boundary on a distinguished étale
neighbourhood. If its preimage on the punctured chart comes from
a germ on the base then that germ bounds the original class. -/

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

variable (c : PointExcision (schemeMap P) x y)

theorem le_base_of_testMap (g : P ⟶ testObj U) (D : P.left.Opens) : D ≤ P.hom ⁻¹ᵁ U := by
  intro z _
  have he : g.left ≫ U.ι = P.hom := MorphismProperty.Over.w g
  change P.hom z ∈ U
  rw [← he]
  exact (g.left z).property

theorem chartSupport_eq_of_connecting (g : P ⟶ testObj U) (i : D ≤ P.hom ⁻¹ᵁ U)
    (a : ClosureH F x U (n + 1)) (b : cohomology (openTest P (awayPoint y)) F n)
    (hb : connecting F (openInclusion P (awayPoint y)) n b = onClosure F c g (n + 1) a) :
    chartSupport c i F (n + 1) a =
      connecting F (inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D)) n
        (res F (inside inf_le_right) n b) := by
  rw [chartSupport_onClosure c i g, ← hb]
  exact (connecting_map (inside inf_le_left) (openInclusion P (awayPoint y))
    (inside inf_le_right) (openInclusion P D)
    (by rw [inside_inclusion, inside_inclusion]) b).symm

theorem germBoundary_of_chart (h : x ∈ U) (g : P ⟶ testObj U)
    (a : ClosureH F x U (n + 1)) (b : cohomology (openTest P (awayPoint y)) F n)
    (hb : connecting F (openInclusion P (awayPoint y)) n b = onClosure F c g (n + 1) a)
    (d : Germ F x n) (hd : germPull t c n d = chartGerm t y n b) :
    germBoundary F x n d = pointClass F x h (n + 1) a := by
  obtain ⟨V, k, v, rfl⟩ := exists_germ d
  obtain ⟨D, hy, i, he⟩ := chartGerm_eq_germPull t c k v b hd.symm
  have j := le_base_of_testMap g D
  have l : D ≤ P.hom ⁻¹ᵁ (V ⊓ U) := fun _ hz => ⟨i hz, j hz⟩
  have hw : x ∈ V ⊓ U := ⟨k, h⟩
  rw [germBoundary_germ, ← pointClass_res hw inf_le_left, ← pointClass_res hw inf_le_right,
    ← sub_eq_zero, ← map_sub]
  apply pointClass_zero_of_chart c hw hy l
  rw [map_sub, sub_eq_zero, chartSupport_res c l i, chartSupport_res c l j,
    chartSupport_boundary, chartSupport_eq_of_connecting c g j a b hb, he]

theorem germPull_eq_zero_of_res (h : x ∈ U) (g : P ⟶ testObj U)
    (a : OpenH F U n) (he : res F g n a = 0) :
    germPull t c n (germ F x h n (openRes F inf_le_left n a)) = 0 := by
  rw [germPull_of_chart t c h g, openRes, res_comp,
    testObj_hom_ext (toOpen P (c.outside g) ≫ testMap inf_le_left)
      (openInclusion P (awayPoint y) ≫ g),
    ← res_comp, he, map_zero, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
