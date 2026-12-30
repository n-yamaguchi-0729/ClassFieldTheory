/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundHorizontalCover
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundVerticalCover

/-! # A single coherent modulus for the norm of a Galois cover

A finite family of trace witnesses on the compactification fixes the exponent
before a curve is chosen. Pullback of that power takes care of the contact
order of each curve with the boundary. The component norm then maps into
the norm subgroup of the original cover.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsIntegral U.toScheme] [IsNormal U.toScheme]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField)

section

variable (W : FiniteEtale U.toScheme) [IsGalois W] {r : ℕ}

include e in
/-- The same exponent gives the norm inclusion for any completion of
any normalized curve and any connected component above it. -/
theorem GlobalTraceBound.component_norm {T : Scheme.{u}} [IsIntegral T]
    (x : T ⟶ U.toScheme) (V : FiniteEtale T) [ConnectedSpace V.left]
    (l : V.left ⟶ W.left) (hl : l ≫ W.hom = V.hom ≫ x)
    [Mono (Limits.pullback.lift l V.hom hl)]
    (t : T ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    {m : CurveModel T} (c : CurveRestriction x m) (h : GlobalTraceBound W.hom r)
    (a : m.Group) (ha : a ∈ c.condition (boundaryPower U r)) :
    (curveEquiv t m).symm a ∈ normSubgroup t V := by
  cases c with
  | vertical v d j g hj hg =>
    exact h.vertical_mem_normSubgroup W x V l hl t v d j g hj hg a ha
  | horizontal K j g hj hg =>
    have := isTotallyComplex_of_curve e x K j
    exact h.horizontal_condition_mem_normSubgroup W x V l hl t K j g hj hg a ha

include e in
/-- Every local ray condition defined by this power maps into the ambient norm. -/
theorem GlobalTraceBound.fromCurve_mem_norm (h : GlobalTraceBound W.hom r)
    (C : ClosedCurve p) (a : C.model.Group)
    (ha : a ∈ modulusConditions q p (boundaryPower U r) C) :
    fromCurve p C a ∈ normSubgroup p W := by
  obtain ⟨V, _, l, _, hl, _⟩ := exists_mono_galois_lift C.inclusion W
  have := connectedSpace_left_of_isConnected V
  rw [← push_normalization]
  apply norm_le_comap p W C V l hl
  exact h.component_norm e W C.inclusion V l hl C.base
    (CurveRestriction.ofFinite q C.inclusion C.model) a ha

include e in
/-- Existence of a global conductor. The cover may be nonabelian. -/
theorem exists_modulus_norm :
    ∃ r, modulusRelations q p (boundaryPower U r) ≤ (normSubgroup p W).comap (cycles p) := by
  have := connectedSpace_left_of_isConnected W
  have := q.arithmetic_noetherian
  let f : W.left ⟶ U.toScheme := W.hom
  have : IsFiniteEtale f := W.prop
  have : Surjective f := IsFiniteEtale.surjective f
  obtain ⟨r, hr⟩ := exists_global_trace_bound f
  refine ⟨r, ?_⟩
  have h := (modulusFamily_norm_iff q p W (boundaryPower U r)).mpr
    (hr.fromCurve_mem_norm q p e W)
  rw [modulusFamily_ker] at h
  exact h

end

include e in
theorem modulusFamily_hasConductors : (modulusFamily q p).HasConductors := by
  intro W _ _
  obtain ⟨r, hr⟩ := exists_modulus_norm q p e W
  refine ⟨OrderDual.toDual (boundaryPower U r), ?_⟩
  rw [modulusFamily_ker]
  exact hr

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
