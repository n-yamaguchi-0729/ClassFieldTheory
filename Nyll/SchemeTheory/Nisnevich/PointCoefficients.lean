/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenCoefficients
public import Nyll.SchemeTheory.Nisnevich.PointCohomology

/-! # Change of coefficients for local cohomology at a point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open OrderDual

variable {X : Scheme.{u}}
    {F G L : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) {n : ℕ}
variable {x : X} {U V : X.Opens}

/-- Change coefficients on a neighbourhood, with support in a point closure. -/
def closureMap (x : X) (U : X.Opens) (n : ℕ) : ClosureH F x U n →+ ClosureH G x U n :=
  relMap t (inf_le_left : U ⊓ awayPoint x ≤ U) n

theorem closureMap_res (h : U ≤ V) (a : ClosureH F x V n) :
    closureMap t x U n (closureRes F x h n a) =
      closureRes G x h n (closureMap t x V n a) :=
  relMap_relRes t inf_le_left inf_le_left (inf_le_inf_right (awayPoint x) h) h a

theorem closureMap_forget (a : ClosureH F x U n) :
    openMap t U n (closureForget F x U n a) = closureForget G x U n (closureMap t x U n a) :=
  openMap_relForget t (inf_le_left : U ⊓ awayPoint x ≤ U) a

theorem closureMap_id (a : ClosureH F x U n) : closureMap (𝟙 F) x U n a = a :=
  relMap_id (F := F) (inf_le_left : U ⊓ awayPoint x ≤ U) a

theorem closureMap_comp (s : G ⟶ L) (a : ClosureH F x U n) :
    closureMap (t ≫ s) x U n a = closureMap s x U n (closureMap t x U n a) :=
  relMap_comp t s (inf_le_left : U ⊓ awayPoint x ≤ U) a

/-- The induced map on the direct limit over all neighbourhoods of `x`. -/
def pointMap (x : X) (n : ℕ) : PointH F x n →+ PointH G x n := by
  classical
  refine AddCommGroup.DirectLimit.lift (pointStage F x n) (pointStageMap F x n) (PointH G x n)
    (fun V => (pointClass G x (ofDual V).mem n).comp
      (closureMap t x (ofDual V).toOpens n)) ?_
  intro V W h a
  have i : (ofDual W).toOpens ≤ (ofDual V).toOpens := h
  exact (congrArg (pointClass G x (ofDual W).mem n)
    (closureMap_res t (x := x) (n := n) i a)).trans
      (pointClass_res (ofDual W).mem i (closureMap t x (ofDual V).toOpens n a))

theorem pointMap_class (h : x ∈ U) (a : ClosureH F x U n) :
    pointMap t x n (pointClass F x h n a) = pointClass G x h n (closureMap t x U n a) := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := pointStage F x n) (f := pointStageMap F x n)
    (PointH G x n) (fun V => (pointClass G x (ofDual V).mem n).comp
      (closureMap t x (ofDual V).toOpens n)) _ (toDual (⟨U, h⟩ : OpenNhdsOf x)) a

theorem pointMap_id (a : PointH F x n) : pointMap (𝟙 F) x n a = a := by
  obtain ⟨U, h, b, rfl⟩ := exists_pointClass a
  rw [pointMap_class, closureMap_id]

theorem pointMap_comp (s : G ⟶ L) (a : PointH F x n) :
    pointMap (t ≫ s) x n a = pointMap s x n (pointMap t x n a) := by
  obtain ⟨U, h, b, rfl⟩ := exists_pointClass a
  rw [pointMap_class, pointMap_class, pointMap_class, closureMap_comp]

end AlgebraicGeometry.Scheme.Nisnevich
