/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveQuotient
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianOpen

/-! # A curve criterion for extending zero-cycle maps to discrete groups -/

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

variable {A : Type*} [AddCommGroup A] (f : ZeroCycle X →+ A)

/-- Each restriction to a normalized curve kills the relations of some open
subgroup of that curve's class group. No joint choice of modulus is required. -/
def RespectsCurveRelations : Prop :=
  let := p.arithmetic_jacobson
  ∀ C : ClosedCurve p, ∃ L : OpenAddSubgroup C.model.Group,
    C.model.relations L ≤ (f.comp (ZeroCycle.push C.inclusion)).ker

theorem respectsCurveRelations_iff :
    RespectsCurveRelations p f ↔ ∃ L : CurveConditions p, curveRelations p L ≤ f.ker := by
  let := p.arithmetic_jacobson
  constructor
  · intro h
    choose L he using h
    exact ⟨L, iSup_le fun C => AddSubgroup.map_le_iff_le_comap.mpr (he C)⟩
  · rintro ⟨L, h⟩ C
    exact ⟨L C, AddSubgroup.map_le_iff_le_comap.mp (iSup_le_iff.mp h C)⟩

variable [TopologicalSpace A] [DiscreteTopology A]

theorem respectsCurveRelations_of_lift (g : Classes p →ₜ+ A)
    (he : ∀ a, g (cycles p a) = f a) : RespectsCurveRelations p f := by
  let U : OpenAddSubgroup (Classes p) :=
    ⟨g.toAddMonoidHom.ker, (isOpen_discrete ({0} : Set A)).preimage g.continuous⟩
  apply (respectsCurveRelations_iff p f).mpr
  refine ⟨restrictToCurves p U, ?_⟩
  rw [curveRelations_eq]
  intro a ha
  rw [AddMonoidHom.mem_ker, ← he]
  exact curveSubgroup_le_restriction p U ha

/-- Extension to the completed local groups is controlled on the individual curves. -/
theorem respectsCurveRelations_iff_wiesend :
    RespectsCurveRelations p f ↔ ∃! g : Classes p →ₜ+ A, ∀ a, g (cycles p a) = f a := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := (respectsCurveRelations_iff p f).mp h
    obtain ⟨g, hc, -, he⟩ := exists_lift_of_curveRelations p L f hL
    refine ⟨⟨g, hc⟩, he, ?_⟩
    intro k hk
    apply DFunLike.coe_injective
    exact (cycles_dense p).equalizer k.continuous hc
      (funext fun a => (hk a).trans (he a).symm)
  · rintro ⟨g, he, -⟩
    exact respectsCurveRelations_of_lift p f g he

/-- The same test gives a unique map out of the henselian group. -/
theorem respectsCurveRelations_iff_henselian :
    RespectsCurveRelations p f ↔
      ∃! g : HenselianClasses p →ₜ+ A, ∀ a, g (henselianCycles p a) = f a := by
  rw [respectsCurveRelations_iff_wiesend]
  let : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have := isUniformAddGroup_of_addCommGroup (G := A)
  have := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace A
  let e := henselianHomEquiv p A
  have eq (g : Classes p →ₜ+ A) (a) : e g (henselianCycles p a) = g (cycles p a) := by
    rw [show e = henselianHomEquiv p A from rfl, henselianHomEquiv_apply, henselianInclusion_cycles]
  constructor
  · rintro ⟨g, he, hu⟩
    refine ⟨e g, fun a => (eq g a).trans (he a), ?_⟩
    intro k hk
    obtain ⟨b, rfl⟩ := e.surjective k
    exact congrArg e (hu b fun a => (eq b a).symm.trans (hk a))
  · rintro ⟨g, he, hu⟩
    obtain ⟨b, rfl⟩ := e.surjective g
    exact ⟨b, fun a => (eq b a).symm.trans (he a),
      fun k hk => e.injective (hu (e k) fun a => (eq k a).trans (hk a))⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
