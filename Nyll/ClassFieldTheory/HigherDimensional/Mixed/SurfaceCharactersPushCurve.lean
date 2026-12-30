/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestrictionUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCohomology
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFiniteCurve

/-! # Computing the ambient relations on finite curves of the compactification -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsNoetherian X] [JacobsonSpace X] (I : Modulus U)

namespace CurveRestriction

variable (C : ClosedCurve p) {m : CurveModel C.normalized} (r : CurveRestriction C.inclusion m)

local notation "W" => Scheme.Hom.opensRange r.embedding
local notation "j" => Scheme.Hom.isoOpensRange r.embedding

omit [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] in
theorem push_extension_order (a : K r.completion.functionField 1) :
    letI := extension_isFinite q C r
    restrictCycle U (ZeroCycle.push r.extension (milnorOrderCycle r.completion a)) =
      ZeroCycle.push C.inclusion (ZeroCycle.push (j).inv
        (restrictCycle W (milnorOrderCycle r.completion a))) := by
  have := extension_isFinite q C r
  have h := restrictCurvePrincipalCycle q C r a
  rw [curvePrincipalCycle_eq_push, AddEquiv.apply_symm_apply] at h
  simp only [curveProjection_subschemeι] at h
  exact h

omit [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] in
theorem ker_map_eq_finiteCurveRelations :
    letI := extension_isFinite q C r
    (r.cycleMap I).ker.map (ZeroCycle.push C.inclusion) =
      finiteCurveRelations U I.val r.extension := by
  have := extension_isFinite q C r
  ext z
  rw [mem_finiteCurveRelations_iff, r.preimage_open]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [cycleMap_ker_eq_openPrincipal] at hy
    obtain ⟨a, ha, he⟩ := hy
    refine ⟨a, ha, ?_⟩
    change restrictCycle W (milnorOrderCycle r.completion a) = ZeroCycle.push (j).hom y at he
    rw [push_extension_order q p C r, he, ← AddMonoidHom.comp_apply (ZeroCycle.push (j).inv),
      ← ZeroCycle.push_comp]
    simp only [Iso.hom_inv_id, ZeroCycle.push_id, AddMonoidHom.id_apply]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, cycleMap_ker_of_openCongruences C r I a ha, (push_extension_order q p C r a).symm⟩

end CurveRestriction

local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)

theorem modulusRelations_eq_finiteCurveRelations :
    modulusRelations q p I =
      ⨆ C : ClosedCurve p, letI := extension_isFinite q C (r C)
        finiteCurveRelations U I.val (r C).extension := by
  rw [modulusRelations_eq_curveKernels]
  exact iSup_congr fun C => ker_map_eq_finiteCurveRelations q p I C (r C)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
