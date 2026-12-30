/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureFiniteBoundary
public import Nyll.SchemeTheory.Nisnevich.PunctureInclusion
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal

/-! # The coniveau differential as a local punctured-germ boundary

For each incident curve and closed point of codimension two,
the component of the coniveau differential is obtained by placing
the curve class on its branch, forgetting that support, and applying
the local connecting map. No assumptions on the coefficients enter. -/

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

variable [IsIntegral X] (hd : coheight z.val = 2) (p : PointOne X) (hp : p.val ⤳ z.val)

include hd hp in
theorem coheight_of_incident : coheight p.val = 1 := by
  have hz : z.val < p.val := by
    refine ⟨hp, fun he => p.not_isClosed ?_⟩
    rw [(hp.antisymm he).eq]
    exact mem_closedPoints_iff.mp z.property
  have hg : p.val < genericPoint X := by
    refine ⟨genericPoint_specializes _, fun he => ?_⟩
    have e : genericPoint X = p.val := ((genericPoint_specializes p.val).antisymm he).eq
    have h : height (genericPoint X) = 1 := e.symm ▸ p.property
    exact (by decide : (1 : ℕ∞) ≠ 2) ((coheight_closedPoint h z).symm.trans hd)
  refine le_antisymm ?_ (le_add_self.trans (coheight_add_one_le hg))
  apply (ENat.add_le_add_iff_right ENat.one_ne_top).mp
  exact (coheight_add_one_le hz).trans (hd.le.trans (by decide))

/-- An incident one-dimensional point is a branch through the centre. -/
abbrev incident : Branch z.val := ⟨p.val, hp, coheight_of_incident hd p hp⟩

theorem forgetPairs_singleClass (q : Branch z.val) (h : z.val ∈ U)
    (a : ClosureH F q.val (U ⊓ awayPoint z.val) n) :
    forgetPairs F z.val n (singleClass hd q h F n a) =
      germ F z.val h n (closureForget F q.val (U ⊓ awayPoint z.val) n a) :=
  forgetPairs_class (F := F) (n := n) (P := Pair.single hd h q) a

variable [NoetherianSpace X]

theorem pointBoundary_local (a : PointH F p.val n) :
    closedPointLocalEquiv F z (n + 1) (projection F z (n + 1) (pointBoundary F p n a)) =
      germBoundary F z.val n
        (forgetPairs F z.val n (includeBranch hd (incident hd p hp) F n a)) := by
  obtain ⟨S, b, rfl⟩ := exists_puncturedClass p a
  obtain ⟨U, h, i, j⟩ := exists_separating_open z S
  let q := incident hd p hp
  have e : pointClass F q.val (q.mem hd h) n (closureRes F p.val i n b) =
      puncturedClass F p S n b := pointClass_res (q.mem hd h) i b
  rw [pointBoundary_class, finiteBoundary_local z h i j, ← closureForget_res, ← e]
  exact congrArg (germBoundary F z.val n)
    ((forgetPairs_singleClass hd q h (closureRes F p.val i n b)).symm.trans
      (congrArg (forgetPairs F z.val n)
        (includeBranch_class hd q h (closureRes F p.val i n b)).symm))

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
