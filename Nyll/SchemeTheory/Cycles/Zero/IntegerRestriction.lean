/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.OverIntegers
public import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.OpenImmersionPieces
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.LocalizationSequence

/-! # Arithmetic Chow restriction to an arbitrary open immersion -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.IntegerChowZero

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    (j : Y ⟶ X) [IsOpenImmersion j]

open Function.locallyFinsuppWithin

attribute [local instance] jacobsonSpace_spec_uliftInt

/-- Restriction to the open subscheme along any presentation of it. -/
def restrict : IntegerChowZero p →+ IntegerChowZero q :=
  chowGroupRestrict integerChowSituation p q j (specULiftZIsTerminal.hom_ext _ _) 0

theorem restrict_surjective : Function.Surjective (restrict p q j) := by
  intro a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨c, rfl⟩ := cycleGroupRestrict_surjective integerChowSituation p q j
    (specULiftZIsTerminal.hom_ext _ _) 0 b
  exact ⟨QuotientAddGroup.mk c, rfl⟩

theorem restrict_point_eq_zero [QuasiCompact p] (x : closedPoints X) (hx : x.val ∉ Set.range j) :
    restrict p q j (classOf p (ZeroCycle.point x)) = 0 := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace p
  let b := ZeroCycle.equiv integerChowSituation integer_dimension_zero p (ZeroCycle.point x)
  have he : cycleGroupRestrict integerChowSituation p q j (specULiftZIsTerminal.hom_ext _ _)
      0 b = 0 := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro y
    change ZeroCycle.toCycle (ZeroCycle.point x) (j y) = 0
    rw [ZeroCycle.toCycle_point, single_apply, ite_eq_right (fun e => hx ⟨y, e⟩)]
  exact (congrArg (QuotientAddGroup.mk' (rationalEquivalences integerChowSituation q 0))
    he).trans (map_zero _)

/-- A non-surjective open immersion loses the class of at least one closed point. -/
theorem exists_point_restrict_eq_zero [QuasiCompact p] (h : ¬ Surjective j) :
    ∃ x : closedPoints X, restrict p q j (classOf p (ZeroCycle.point x)) = 0 := by
  have := p.arithmetic_jacobson
  have hn : (Set.range j)ᶜ.Nonempty := Set.nonempty_compl.mpr
    (fun he => h ⟨Set.range_eq_univ.mp he⟩)
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hn
    j.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
  exact ⟨⟨x, hc⟩, restrict_point_eq_zero p q j _ hx⟩

end AlgebraicGeometry.IntegerChowZero
