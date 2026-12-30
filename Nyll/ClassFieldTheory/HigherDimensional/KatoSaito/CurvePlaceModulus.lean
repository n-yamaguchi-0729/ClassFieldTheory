/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusOrder
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRay
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed

/-! # From ideal sheaf moduli to the actual places of an open curve

The coefficients use the stalk ideals on the chosen smooth compactification.
The finite support is proved on the function field of the original open curve.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]

local notation "E" => openSourcePlaceEquiv d j
local notation "V" => j.opensRange

omit [IsProper d] [IsCurve k (j ≫ d)] in
/-- The coefficient at an actual closed point of the completion. -/
def closedOrder (J : Modulus V) (x : closedPoints D) : ℕ :=
  let _ := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  J.orderAt (Set.range_nonempty j) x.val

omit [IsProper d] [IsCurve k (j ≫ d)] in
theorem closedOrder_pos_iff (J : Modulus V) (x : closedPoints D) :
    0 < closedOrder d j J x ↔ x.val ∈ J.val.support := by
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  exact J.orderAt_pos_iff (Set.range_nonempty j) x.val

/-- The ray modulus at the places of the original function field. -/
def curvePlaceModulus (J : Modulus V) : CurveModulus (j ≫ d) := by
  let _ : Algebra k T.functionField := (baseToFunctionField (j ≫ d)).toAlgebra
  refine Finsupp.ofSupportFinite (fun w => closedOrder d j J ((E).symm w)) ?_
  apply (openSourceBoundaryPlaces_finite d j).subset
  intro w hw
  obtain ⟨x, rfl⟩ := (E).surjective w
  change closedOrder d j J ((E).symm ((E) x)) ≠ 0 at hw
  rw [Equiv.symm_apply_apply, ← Nat.pos_iff_ne_zero, closedOrder_pos_iff] at hw
  apply (openSourcePlaceEquiv_mem_boundary_iff d j x).mpr
  exact fun hx => (isModulus_iff V _).mp J.property _ hx hw

theorem curvePlaceModulus_apply (J : Modulus V) (x : closedPoints D) :
    curvePlaceModulus d j J ((E) x) = closedOrder d j J x := by
  exact congrArg (closedOrder d j J) ((E).symm_apply_apply x)

theorem curvePlaceModulus_stalk (J : Modulus V) (x : closedPoints D) :
    J.val.stalkIdeal x.val =
      IsLocalRing.maximalIdeal (D.presheaf.stalk x.val) ^ curvePlaceModulus d j J ((E) x) := by
  rw [curvePlaceModulus_apply]
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  exact J.stalkIdeal_orderAt (Set.range_nonempty j) x.val

theorem curvePlaceModulus_anti : Antitone (curvePlaceModulus d j) := by
  intro A B h w
  obtain ⟨x, rfl⟩ := (E).surjective w
  rw [curvePlaceModulus_apply, curvePlaceModulus_apply]
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  exact Modulus.orderAt_anti (Set.range_nonempty j) x.val h

end HigherDimensionalClassFieldTheory.KatoSaito
