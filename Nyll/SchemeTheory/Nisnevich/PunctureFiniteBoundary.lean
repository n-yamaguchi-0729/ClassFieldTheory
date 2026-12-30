/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureFiniteProjection
public import Nyll.SchemeTheory.Nisnevich.PunctureBoundary
public import Nyll.SchemeTheory.Nisnevich.PointBoundary

/-! # The component of the boundary on a finite complement -/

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

theorem exists_separating_open (z : closedPoints X) (S : Finset (closedPoints X)) :
    ∃ U : X.Opens, z.val ∈ U ∧ U ⊓ awayPoint z.val ≤ punctured S ∧
      ∀ q ∈ S, z ≠ q → U ≤ punctured {q} := by
  classical
  refine ⟨punctured (S.erase z), (closedPoint_mem_punctured _ _).mpr (Finset.notMem_erase _ _),
    ?_, fun q hq e => punctured_antitone
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨e.symm, hq⟩))⟩
  have hs : S ⊆ insert z (S.erase z) := by
    intro q hq
    by_cases e : q = z
    · exact Finset.mem_insert.mpr (Or.inl e)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨e, hq⟩))
  refine le_trans ?_ (punctured_antitone hs)
  rw [punctured_insert, punctured_singleton, inf_comm]

theorem finiteBoundary_local (z : closedPoints X) (h : z.val ∈ U)
    (i : U ⊓ awayPoint z.val ≤ punctured S)
    (j : ∀ q ∈ S, z ≠ q → U ≤ punctured {q}) (a : OpenH F (punctured S) n) :
    closedPointLocalEquiv F z (n + 1)
      (projection F z (n + 1) (finiteBoundary F S n a)) =
        germBoundary F z.val n (germ F z.val h n (openRes F i n a)) := by
  let b : FiniteSupportH F S (n + 1) := relBoundary F le_top n a
  refine (finiteAt_projection z h i j b).trans ?_
  rw [germBoundary_germ]
  exact congrArg (pointClass F z.val h (n + 1))
    (relBoundary_res inf_le_left le_top i le_top a).symm

variable [NoetherianSpace X]

theorem pointBoundary_off_closure (z : closedPoints X) (p : PointOne X)
    (he : ¬ p.val ⤳ z.val) (a : PointH F p.val n) :
    projection F z (n + 1) (pointBoundary F p n a) = 0 := by
  obtain ⟨S, b, rfl⟩ := exists_puncturedClass p a
  obtain ⟨U, h, i, j⟩ := exists_separating_open z S
  let V := U ⊓ awayPoint p.val
  have k : z.val ∈ V := ⟨h, (mem_awayPoint _ _).mpr he⟩
  have l : V ⊓ awayPoint z.val ≤ punctured S := (inf_le_inf_right _ inf_le_left).trans i
  have m : ∀ q ∈ S, z ≠ q → V ≤ punctured {q} :=
    fun q hq e => inf_le_left.trans (j q hq e)
  have e : closureRes F p.val l n b = 0 :=
    relH_empty (F := F) (n := n) inf_le_left
      (inf_eq_left.mpr (show V ⊓ awayPoint z.val ≤ awayPoint p.val from
        inf_le_left.trans inf_le_right)) _
  apply (closedPointLocalEquiv F z (n + 1)).injective
  rw [map_zero, pointBoundary_class, finiteBoundary_local z k l m, ← closureForget_res,
    e, map_zero, map_zero, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
