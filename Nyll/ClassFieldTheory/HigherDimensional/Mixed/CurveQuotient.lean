/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCongruence

/-! # The cycle presentation of open quotients with curve conditions -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (L : CurveConditions p)

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]

/-- The curve conditions suffice to extend a cycle homomorphism continuously.
No finiteness of the target or uniformity over curves is required. -/
theorem exists_lift_of_curveRelations [IsTopologicalAddGroup B] (f : ZeroCycle X →+ B)
    (hf : curveRelations p L ≤ f.ker) :
    ∃ g : Classes p →+ B, Continuous g ∧ curveSubgroup p L ≤ g.ker ∧
      ∀ a, g (cycles p a) = f a := by
  let := p.arithmetic_jacobson
  have h (C : ClosedCurve p) :
      C.model.relations (L C) ≤ (f.comp (ZeroCycle.push C.inclusion)).ker := by
    exact AddSubgroup.map_le_iff_le_comap.mp ((iSup_le_iff.mp hf) C)
  choose u hc hu he using fun (C : ClosedCurve p) => C.model.exists_lift_mod_open (L C)
    (f.comp (ZeroCycle.push C.inclusion)) (h C)
  obtain ⟨g, ⟨hg, hd, hgu⟩, -⟩ :=
    existsUnique_lift p f u hc fun C x => he C (ZeroCycle.point x)
  refine ⟨g, hg, iSup_le fun C => AddSubgroup.map_le_iff_le_comap.mpr ?_, hd⟩
  intro a ha
  change g (fromCurve p C a) = 0
  rw [hgu]
  exact hu C ha

/-- Pushing forward all the individual curve relations generates the
*entire* preimage, even when different curves meet. -/
theorem curveRelations_eq :
    curveRelations p L = (curveSubgroup p L).comap (cycles p) := by
  let := p.arithmetic_jacobson
  apply le_antisymm
  · refine iSup_le fun C => AddSubgroup.map_le_iff_le_comap.mpr ?_
    intro a ha
    change cycles p (ZeroCycle.push C.inclusion a) ∈ curveSubgroup p L
    rw [← fromCurve_cycles]
    exact fromCurve_mem_curveSubgroup p L C ha
  let q := QuotientAddGroup.mk' (curveRelations p L)
  obtain ⟨g, -, hg, he⟩ := exists_lift_of_curveRelations p L q
    (fun a ha => (QuotientAddGroup.eq_zero_iff a).mpr ha)
  intro a ha
  apply (QuotientAddGroup.eq_zero_iff a).mp
  exact (he a).symm.trans (hg ha)

/-- Comparison in both directions, induced by the cycle map. -/
def curveQuotientEquiv :
    (ZeroCycle X ⧸ curveRelations p L) ≃ₜ+ (Classes p ⧸ curveSubgroup p L) :=
  ProCGroups.denseOpenQuotientAddEquiv (cycles p) continuous_of_discreteTopology
    (cycles_dense p) _ ⟨_, isOpen_curveSubgroup p L⟩ (curveRelations_eq p L).symm

@[simp]
theorem curveQuotientEquiv_mk (a : ZeroCycle X) :
    curveQuotientEquiv p L (QuotientAddGroup.mk' (curveRelations p L) a) =
      QuotientAddGroup.mk' (curveSubgroup p L) (cycles p a) := rfl

@[simp]
theorem curveQuotientEquiv_symm_cycles (a : ZeroCycle X) :
    (curveQuotientEquiv p L).symm (QuotientAddGroup.mk' (curveSubgroup p L) (cycles p a)) =
      QuotientAddGroup.mk' (curveRelations p L) a :=
  (curveQuotientEquiv p L).symm_apply_apply (QuotientAddGroup.mk' (curveRelations p L) a)

/-- Every open subgroup contains one determined by separate conditions on curves. -/
theorem curveSubgroup_le_restriction (U : OpenAddSubgroup (Classes p)) :
    curveSubgroup p (restrictToCurves p U) ≤ U.toAddSubgroup :=
  (curveSubgroup_le_iff p _ U).mpr le_rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
