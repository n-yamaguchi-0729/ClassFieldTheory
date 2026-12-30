/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalBase

/-! # Testing the boundary on proper number field curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

section Test

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

theorem fromTest_mem_boundary {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T)
    (i : T ⟶ X) [IsFinite i] {a : m.Group} (ha : a ∈ m.boundary) :
    fromTest p m i a ∈ boundary p := by
  have := p.arithmetic_jacobson
  let _ : TopologicalSpace (IntegerChowZero p) := ⊥
  have : DiscreteTopology (IntegerChowZero p) := ⟨rfl⟩
  obtain ⟨ψ, hc, hk, he⟩ := m.exists_lift_mod_boundary (i ≫ p)
    ((IntegerChowZero.push (i ≫ p) p i rfl).comp (IntegerChowZero.classOf (i ≫ p))) (by
      intro f hf
      rw [AddMonoidHom.comp_apply, ZeroCycle.integerClassOf_principal _ _ hf, map_zero])
  have eq : (toChowZero p).comp (fromTest p m i) = ψ := by
    apply m.continuous_hom_ext ((continuous_toChowZero p).comp (continuous_fromTest p m i)) hc
    intro d
    rw [AddMonoidHom.comp_apply, fromTest_cycles, toChowZero_cycles, he,
      AddMonoidHom.comp_apply]
    exact (IntegerChowZero.push_classOf (i ≫ p) p i rfl d).symm
  rw [← toChowZero_ker]
  exact (DFunLike.congr_fun eq a).trans (hk ha)

end Test

variable {T : Scheme.{u}} [IsIntegral T]

/-- A proper open model of a number field contains every finite place. -/
theorem surjective_numberRing_of_proper
    (K : Type u) [Field K] [NumberField K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (r : T ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper r] : Surjective j := by
  let s := specULiftZIsTerminal.from (Spec (.of (𝓞 K)))
  have : IsProper (j ≫ s) := by rw [specULiftZIsTerminal.hom_ext (j ≫ s) r]; infer_instance
  have := IsProper.of_comp j s
  have := j.isDominant_of_isOpenImmersion
  exact surjective_of_isDominant_of_isClosed_range _ j.isClosedMap.isClosed_range

omit [IsIntegral T] in
/-- A proper vertical curve contributes no boundary. -/
theorem vertical_boundary_eq_bot (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : T ⟶ Spec (.of (PrimeField v))) [IsCurve _ c]
    [SmoothOfRelativeDimension 1 c] (r : T ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper r] :
    (CurveModel.vertical v c).boundary = ⊥ := by
  have : IsProper (c ≫ primeMap v) := by
    rw [specULiftZIsTerminal.hom_ext (c ≫ primeMap v) r]
    infer_instance
  have := IsProper.of_comp c (primeMap v)
  exact curveBoundary_eq_bot c

/-- Horizontal proper tests suffice. Any such test, regardless of its
degree over its image, can also be used in the forward implication. -/
theorem boundary_le_iff {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [IsProper p] (H : AddSubgroup (Classes p)) :
    boundary p ≤ H ↔
      ∀ {Y : Scheme.{u}} [IsIntegral Y] (K : Type u) [Field K] [NumberField K]
        (j : Y ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j] (i : Y ⟶ X) [IsFinite i],
        (CurveModel.horizontal K j).boundary ≤
          H.comap (fromTest p (.horizontal K j) i) := by
  constructor
  · intro h Y hY K k hK j hj i hi a ha
    exact h (fromTest_mem_boundary p _ i ha)
  · intro h
    have ht {Y : Scheme.{u}} [IsIntegral Y] (m : CurveModel Y) (i : Y ⟶ X) [IsFinite i] :
        m.boundary ≤ H.comap (fromTest p m i) := by
      cases m with
      | vertical v c =>
        rw [vertical_boundary_eq_bot v c (i ≫ p)]
        exact bot_le
      | horizontal K j => exact h K j i
    refine iSup_le fun C => AddSubgroup.map_le_iff_le_comap.mpr ?_
    simpa only [fromTest_inclusion] using ht C.model C.inclusion

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
