/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLayer
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportProjection

/-! # Restricting classes to points in a codimension stratum -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

variable (p : Stratum x r)

/-- Restriction to a neighbourhood where only one component of the support remains. -/
def projectNear (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (P : Pair x r) (i : U ≤ P.upper) (j : U ⊓ awayPoint p.val ≤ P.lower) (n : ℕ) :
    PairH F P n →+ ClosureH F p.val U n :=
  relRes F inf_le_left P.le j i n

theorem projectNear_res (i : U ≤ P.upper)
    (j : U ⊓ awayPoint p.val ≤ P.lower) (k : V ≤ U) (a : PairH F P n) :
    closureRes F p.val k n (projectNear p F P i j n a) =
      projectNear p F P (k.trans i) ((inf_le_inf_right _ k).trans j) n a :=
  relRes_comp (F := F) inf_le_left inf_le_left P.le (inf_le_inf_right (awayPoint p.val) k) k j i a

theorem projectNear_pairRes (l : P ≤ Q) (i : U ≤ Q.upper)
    (j : U ⊓ awayPoint p.val ≤ Q.lower) (a : PairH F P n) :
    projectNear p F Q i j n (pairRes F l n a) =
      projectNear p F P (i.trans l.1) (j.trans l.2) n a :=
  relRes_comp (F := F) inf_le_left Q.le P.le j i l.2 l.1 a

theorem projectNear_congr (h : p.val ∈ U) (i : U ≤ P.upper)
    (j : U ⊓ awayPoint p.val ≤ P.lower) (k : p.val ∈ V) (r : V ≤ P.upper)
    (s : V ⊓ awayPoint p.val ≤ P.lower) (a : PairH F P n) :
    pointClass F p.val h n (projectNear p F P i j n a) =
      pointClass F p.val k n (projectNear p F P r s n a) := by
  have hw : p.val ∈ U ⊓ V := ⟨h, k⟩
  rw [← pointClass_res hw (inf_le_left : U ⊓ V ≤ U),
    ← pointClass_res hw (inf_le_right : U ⊓ V ≤ V), projectNear_res, projectNear_res]

variable [NoetherianSpace X]

/-- The value of a relative class in local cohomology at one point. -/
def project (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (P : Pair x r) (n : ℕ) :
    PairH F P n →+ PointH F p.val n :=
  let e := p.exists_projection P.small P.cover
  (pointClass F p.val e.choose_spec.1 n).comp
    (projectNear p F P e.choose_spec.2.1 e.choose_spec.2.2 n)

theorem project_apply (h : p.val ∈ U) (i : U ≤ P.upper)
    (j : U ⊓ awayPoint p.val ≤ P.lower) (a : PairH F P n) :
    project p F P n a = pointClass F p.val h n (projectNear p F P i j n a) :=
  let e := p.exists_projection P.small P.cover
  projectNear_congr p e.choose_spec.1 e.choose_spec.2.1 e.choose_spec.2.2 h i j a

theorem project_res (l : P ≤ Q) (a : PairH F P n) :
    project p F Q n (pairRes F l n a) = project p F P n a := by
  obtain ⟨U, h, i, j⟩ := p.exists_projection Q.small Q.cover
  rw [project_apply p h i j, projectNear_pairRes]
  exact (project_apply p h _ _ a).symm

/-- Projection to local cohomology at a point of the stratum. -/
def component (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Layer F x r n →+ PointH F p.val n := by
  classical
  exact AddCommGroup.DirectLimit.lift (fun P : Pair x r => PairH F P n) (pairStageMap F n)
    (PointH F p.val n) (fun P => project p F P n) (fun _ _ i a => project_res p i a)

theorem component_class (a : PairH F P n) :
    component p F n (layerClass F P n a) = project p F P n a := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := fun P : Pair x r => PairH F P n)
    (f := pairStageMap F n) (PointH F p.val n) (fun P => project p F P n) _ P a

theorem project_eq_zero_of_mem (h : p.val ∈ P.lower) (a : PairH F P n) :
    project p F P n a = 0 := by
  rw [project_apply p h P.le inf_le_left]
  have he : projectNear p F P P.le inf_le_left n a = 0 :=
    MilnorSupport.supportMap_zero_of_factor (G := F) (n := n)
      (testMap (inf_le_left : P.lower ⊓ awayPoint p.val ≤ P.lower)) (testMap P.le)
      (testMap inf_le_left) (testMap P.le) rfl (𝟙 _) (Category.id_comp _) a
  rw [he, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
