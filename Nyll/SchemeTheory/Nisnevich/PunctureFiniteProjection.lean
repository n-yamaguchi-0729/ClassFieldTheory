/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedPointLocal
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportProjection

/-! # Projecting a finite support to a point

The projection to the summand of a closed point is restriction to
the punctured pair on any neighbourhood avoiding the other points.
This describes the projection in local cohomology in all degrees. -/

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

variable {S T : Finset (closedPoints X)} {z : closedPoints X}

theorem relH_congr_eq (h : A ≤ U) (k : B ≤ U) (e : A = B) (a : RelH F h n) :
    relH_congr F n h k e a = relRes F k h e.ge le_rfl n a := by
  subst B
  exact (relRes_id h a).symm

theorem closedPointLocalEquiv_apply (z : closedPoints X) (h : z.val ∈ U)
    (i : U ⊓ awayPoint z.val ≤ punctured {z}) (a : ClosedPointH F z n) :
    closedPointLocalEquiv F z n a = pointClass F z.val h n
      (relRes F inf_le_left (le_top : punctured {z} ≤ ⊤) i le_top n a) := by
  have e : punctured {z} = ⊤ ⊓ awayPoint z.val := by rw [punctured_singleton, top_inf_eq]
  let b : ClosureH F z.val ⊤ n := relH_congr F n le_top inf_le_left e a
  refine (pointClass_res h le_top b).symm.trans (congrArg (pointClass F z.val h n) ?_)
  refine (congrArg (closureRes F z.val (le_top : U ≤ ⊤) n)
    (relH_congr_eq (F := F) (n := n) le_top inf_le_left e a)).trans ?_
  exact relRes_comp (F := F) inf_le_left inf_le_left le_top
    (inf_le_inf_right (awayPoint z.val) (le_top : U ≤ ⊤)) le_top e.ge le_rfl a

/-- Restrict a class with finite support to a single point on a chosen open. -/
def finiteAt (h : z.val ∈ U) (i : U ⊓ awayPoint z.val ≤ punctured S)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    FiniteSupportH F S n →+ PointH F z.val n :=
  (pointClass F z.val h n).comp (relRes F inf_le_left le_top i le_top n)

theorem finiteAt_enlarge (h : z.val ∈ U) (i : U ⊓ awayPoint z.val ≤ punctured T)
    (l : S ⊆ T) (a : FiniteSupportH F S n) :
    finiteAt h i F n (enlargeSupport F l n a) =
      finiteAt h (i.trans (punctured_antitone l)) F n a :=
  congrArg (pointClass F z.val h n)
    (relRes_comp (F := F) inf_le_left le_top le_top i le_top (punctured_antitone l) le_rfl a)

theorem finiteAt_eq_zero {q : closedPoints X} (h : z.val ∈ U)
    (i : U ⊓ awayPoint z.val ≤ punctured {q}) (j : U ≤ punctured {q})
    (a : ClosedPointH F q n) : finiteAt h i F n a = 0 := by
  have e : relRes F (inf_le_left : U ⊓ awayPoint z.val ≤ U)
      (le_top : punctured {q} ≤ ⊤) i le_top n a = 0 :=
    supportMap_zero_of_factor (G := F) (n := n) (testMap inf_le_left) (testMap le_top)
      (testMap i) (testMap le_top) (by rw [testMap_comp, testMap_comp]) (testMap j)
      (testMap_comp j le_top) a
  exact (congrArg (pointClass F z.val h n) e).trans (map_zero _)

theorem finiteAt_projection (z : closedPoints X) (h : z.val ∈ U)
    (i : U ⊓ awayPoint z.val ≤ punctured S)
    (j : ∀ q ∈ S, z ≠ q → U ≤ punctured {q}) (a : FiniteSupportH F S n) :
    closedPointLocalEquiv F z n (projection F z n (fromFinite F S n a)) = finiteAt h i F n a := by
  have e : (closedPointLocalEquiv F z n).toAddMonoidHom.comp
      ((projection F z n).comp (fromFinite F S n)) = finiteAt h i F n := by
    apply finiteSupport_ext
    intro q hq b
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromFinite_pointSupport, pointSupport,
      finiteAt_enlarge]
    by_cases he : z = q
    · subst q
      rw [projection_pointIn]
      exact closedPointLocalEquiv_apply z h _ b
    rw [projection_pointIn_of_ne he, map_zero, finiteAt_eq_zero h _ (j q hq he)]
  exact DFunLike.congr_fun e a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
