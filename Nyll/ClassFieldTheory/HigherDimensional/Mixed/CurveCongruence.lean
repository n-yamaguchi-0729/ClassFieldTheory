/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Density
public import Nyll.ProCGroups.Topologies.DenseOpenQuotient

/-! # Congruence conditions tested on the normalized closed curves

Separate conditions need not be induced by one ideal of a compactification.
They include the conditions obtained from a family of ray class groups. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

namespace CurveModel

variable {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T)

/-- Relations on cycles cutting out an arbitrary open quotient on a curve. -/
def relations (L : OpenAddSubgroup m.Group) : AddSubgroup (ZeroCycle T) :=
  L.toAddSubgroup.comap m.cycles

/-- Descent from cycles through a given open quotient of the local class group. -/
theorem exists_lift_mod_open (L : OpenAddSubgroup m.Group) {B : Type*} [AddCommGroup B]
    [TopologicalSpace B] (φ : ZeroCycle T →+ B) (h : m.relations L ≤ φ.ker) :
    ∃ ψ : m.Group →+ B, Continuous ψ ∧ L.toAddSubgroup ≤ ψ.ker ∧
      ∀ d, ψ (m.cycles d) = φ d := by
  let e := ProCGroups.denseOpenQuotientAddEquiv m.cycles continuous_of_discreteTopology
    m.cycles_dense (m.relations L) L rfl
  let g := (QuotientAddGroup.lift _ φ h).comp e.symm.toAddEquiv.toAddMonoidHom
  let q := QuotientAddGroup.mk' L.toAddSubgroup
  have := QuotientAddGroup.discreteTopology L.isOpen
  refine ⟨g.comp q, (continuous_of_discreteTopology (f := g)).comp
    QuotientAddGroup.continuous_mk, ?_, ?_⟩
  · exact fun a ha => (congrArg g ((QuotientAddGroup.eq_zero_iff a).mpr ha)).trans (map_zero _)
  intro d
  change QuotientAddGroup.lift _ φ h (e.symm (e (QuotientAddGroup.mk' _ d))) = φ d
  rw [ContinuousAddEquiv.symm_apply_apply]
  rfl

end CurveModel

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- A separate open condition on each normalized closed curve. -/
abbrev CurveConditions := ∀ C : ClosedCurve p, OpenAddSubgroup C.model.Group

variable (L : CurveConditions p)

/-- Push the allowed curve relations to cycles on the whole scheme. -/
def curveRelations : AddSubgroup (ZeroCycle X) :=
  let := p.arithmetic_jacobson
  ⨆ C : ClosedCurve p, (C.model.relations (L C)).map (ZeroCycle.push C.inclusion)

/-- The corresponding subgroup on idèle classes. -/
def curveSubgroup : AddSubgroup (Classes p) :=
  ⨆ C : ClosedCurve p, (L C).toAddSubgroup.map (fromCurve p C)

theorem fromCurve_mem_curveSubgroup (C : ClosedCurve p) {a : C.model.Group}
    (ha : a ∈ L C) : fromCurve p C a ∈ curveSubgroup p L :=
  (le_iSup (fun C : ClosedCurve p => (L C).toAddSubgroup.map (fromCurve p C)) C :
    _ ≤ curveSubgroup p L) ⟨a, ha, rfl⟩

theorem isOpen_curveSubgroup : IsOpen (curveSubgroup p L : Set (Classes p)) := by
  apply (isOpen_subgroup_iff p _).mpr
  intro C
  exact AddSubgroup.isOpen_mono (H₂ := (curveSubgroup p L).comap (fromCurve p C))
    (fun _ => fromCurve_mem_curveSubgroup p L C) (L C).isOpen

/-- Restrict a global open subgroup to each curve. -/
def restrictToCurves (U : OpenAddSubgroup (Classes p)) : CurveConditions p :=
  fun C => ⟨U.toAddSubgroup.comap (fromCurve p C), U.isOpen.preimage (continuous_fromCurve p C)⟩

theorem curveSubgroup_le_iff (U : OpenAddSubgroup (Classes p)) :
    curveSubgroup p L ≤ U.toAddSubgroup ↔ L ≤ restrictToCurves p U := by
  simp only [curveSubgroup, iSup_le_iff, AddSubgroup.map_le_iff_le_comap]
  rfl

theorem curveSubgroup_mono : Monotone (curveSubgroup p) := by
  intro L M h
  exact iSup_mono fun C => AddSubgroup.map_mono (h C)

theorem curveRelations_mono : Monotone (curveRelations p) := by
  intro L M h
  exact iSup_mono fun C => AddSubgroup.map_mono (AddSubgroup.comap_mono (h C))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
