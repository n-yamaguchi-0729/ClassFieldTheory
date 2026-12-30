/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePull
public import Nyll.SchemeTheory.Nisnevich.PunctureBoundary
public import Nyll.SchemeTheory.Nisnevich.DivisorExcision

/-! # Testing equality with a boundary by étale excision

For an étale neighbourhood of a point, any open of the chart
containing the chosen lift may be used to detect vanishing. All
support groups here are still computed in the ambient site. -/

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

variable {P : X.Etale} {D E : P.left.Opens} {y : P.left}
    (c : PointExcision (schemeMap P) x y)

/-- Restrict a supported class to an arbitrary subordinate open of the chart. -/
def chartSupport (i : D ≤ P.hom ⁻¹ᵁ U)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    ClosureH F x U n →+
      supported (inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D)) F n :=
  supportMap F (inside inf_le_left) (testMap inf_le_left)
    (toOpen P (chart_puncture c i)) (toOpen P i) (testObj_hom_ext _ _) n

theorem pointClass_zero_of_chart (h : x ∈ U) (hy : y ∈ D) (i : D ≤ P.hom ⁻¹ᵁ U)
    (a : ClosureH F x U n) (ha : chartSupport c i F n a = 0) :
    pointClass F x h n a = 0 := by
  let f := testMap (inf_le_left : U ⊓ awayPoint x ≤ U)
  let g := inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D)
  apply pointClass_zero_of_excision h (P := openTest P D) (c.shrink D hy) (toOpen P i) a
  refine resSupport_zero_of_supportMap g f (toOpen P (chart_puncture c i))
    (toOpen P i) (testObj_hom_ext _ _) ?_ a ha
  intro z hz
  have h' := (mem_range_testMap _ _).mp hz
  have he : (toOpen P i).left ≫ U.ι = D.ι ≫ schemeMap P := MorphismProperty.Over.w _
  have hs : D.ι z ∈ (schemeMap P) ⁻¹ᵁ awayPoint x := by
    change schemeMap P (D.ι z) ∈ awayPoint x
    exact (congrArg (fun u : D.toScheme ⟶ X => u z) he) ▸ h'.2
  rw [c.preimage] at hs
  exact (mem_range_testMap (X := P.left) (inf_le_left : D ⊓ awayPoint y ≤ D) z).mpr
    ⟨z.property, hs⟩

theorem chartSupport_res (i : D ≤ P.hom ⁻¹ᵁ U) (j : D ≤ P.hom ⁻¹ᵁ V) (l : U ≤ V)
    (a : ClosureH F x V n) :
    chartSupport c i F n (closureRes F x l n a) = chartSupport c j F n a :=
  supportMap_comp_of_eq (F := F) (n := n)
    (inside (inf_le_left : D ⊓ awayPoint y ≤ D))
    (testMap (inf_le_left : U ⊓ awayPoint x ≤ U))
    (testMap (inf_le_left : V ⊓ awayPoint x ≤ V))
    (toOpen P (chart_puncture c i)) (toOpen P i) (testObj_hom_ext _ _)
    (testMap (inf_le_inf_right _ l)) (testMap l) (testObj_hom_ext _ _)
    (toOpen P (chart_puncture c j)) (toOpen P j) (testObj_hom_ext _ _) (testObj_hom_ext _ _) a

theorem chartSupport_onClosure (i : D ≤ P.hom ⁻¹ᵁ U) (g : P ⟶ testObj U)
    (a : ClosureH F x U n) :
    chartSupport c i F n a = testClosureRes F P y D n (onClosure F c g n a) :=
  (supportMap_comp_of_eq (F := F) (n := n)
    (inside (inf_le_left : D ⊓ awayPoint y ≤ D))
    (openInclusion P (awayPoint y)) (testMap (inf_le_left : U ⊓ awayPoint x ≤ U))
    (inside inf_le_right) (openInclusion P D) (by rw [inside_inclusion, inside_inclusion])
    (toOpen P (c.outside g)) g (testObj_hom_ext _ _)
    (toOpen P (chart_puncture c i)) (toOpen P i)
    (testObj_hom_ext _ _) (testObj_hom_ext _ _) a).symm

theorem chartSupport_boundary (i : D ≤ P.hom ⁻¹ᵁ U)
    (a : OpenH F (U ⊓ awayPoint x) n) :
    chartSupport c i F (n + 1) (localBoundary F x U n a) =
      connecting F (inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D)) n
        (res F (toOpen P (chart_puncture c i)) n a) :=
  (connecting_map (inside inf_le_left) (testMap inf_le_left)
    (toOpen P (chart_puncture c i)) (toOpen P i) (testObj_hom_ext _ _) a).symm

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
