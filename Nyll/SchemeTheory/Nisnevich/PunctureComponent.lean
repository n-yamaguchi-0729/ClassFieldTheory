/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureForget
public import Nyll.SchemeTheory.Nisnevich.PunctureProjection
public import Nyll.SchemeTheory.Nisnevich.DivisorBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportProjection

/-! # Components of a supported germ at the branches of a surface

Projection to a branch kills classes supported away from its generic
point. On the boundary of a section the component is precisely the
connecting morphism at the codimension-one point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X] {P Q T : Pair x}

open MilnorSupport

variable (p : Branch x) [NoetherianSpace X] (hd : coheight x = 2)

/-- Projection to local cohomology at the generic point of a branch. -/
def component (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    PairGerm F x n →+ PointH F p.val n := by
  classical
  exact AddCommGroup.DirectLimit.lift (fun P : Pair x => PairH F P n) (pairStageMap F n)
    (PointH F p.val n) (fun P => project p hd F P n) (fun _ _ i a => project_res p hd i a)

theorem component_class (a : PairH F P n) :
    component p hd F n (pairClass F P n a) = project p hd F P n a := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := fun P : Pair x => PairH F P n)
    (f := pairStageMap F n) (PointH F p.val n) (fun P => project p hd F P n) _ P a

theorem project_eq_zero_of_mem (h : p.val ∈ P.lower) (a : PairH F P n) :
    project p hd F P n a = 0 := by
  rw [project_apply p hd h P.le inf_le_left]
  have he : projectNear p F P P.le inf_le_left n a = 0 :=
    supportMap_zero_of_factor (G := F) (n := n)
      (testMap (inf_le_left : P.lower ⊓ awayPoint p.val ≤ P.lower)) (testMap P.le)
      (testMap inf_le_left) (testMap P.le) rfl (𝟙 _) (Category.id_comp _) a
  rw [he, map_zero]

theorem component_pairSection [IsLocallyNoetherian X] [IsNormal X]
    (s : F.obj.obj (op (testObj P.lower))) :
    letI := p.dvr
    component p hd F 1 (pairClass F P 1 (pairSection F P s)) =
      codimOneBoundary F p.val (genericSection F P.lower P.generic s) := by
  let := p.dvr
  obtain ⟨U, h, i, j⟩ := p.exists_projection hd P
  rw [component_class, project_apply p hd h i j, ← genericSection_res (punctured_generic_mem h) j,
    codimOneBoundary_section p.val h]
  exact congrArg (pointClass F p.val h 1)
    (supportSectionBoundary_natural (F := F) (testMap inf_le_left) (testMap P.le)
      (testMap j) (testMap i) (by rw [testMap_comp, testMap_comp]) s).symm

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
