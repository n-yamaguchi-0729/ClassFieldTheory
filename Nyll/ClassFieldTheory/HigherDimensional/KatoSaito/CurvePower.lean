/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePlaceModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayTransition

/-! # Boundary powers dominate the ray filtration of the open curve -/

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
    [SmoothOfRelativeDimension 1 (j ≫ d)]

local notation "E" => openSourcePlaceEquiv d j
local notation "V" => j.opensRange
local notation "c" => j ≫ d

theorem curvePlaceModulus_interior (I : Modulus V) (x : closedPoints T) :
    curvePlaceModulus d j I (closedPointPlace c x) = 0 := by
  let _ : Algebra k T.functionField := (baseToFunctionField c).toAlgebra
  rw [← openSourcePlaceEquiv_openClosedPoint d j, curvePlaceModulus_apply]
  apply Nat.eq_zero_of_not_pos
  rw [closedOrder_pos_iff]
  exact (isModulus_iff V _).mp I.property _ (Set.mem_range_self x.val)

omit [IsProper d] [IsCurve k (j ≫ d)] [SmoothOfRelativeDimension 1 (j ≫ d)] in
theorem closedOrder_boundaryPower (x : closedPoints D) (hx : x.val ∉ V) (n : ℕ) :
    n + 1 ≤ closedOrder d j (boundaryPower V n) x := by
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  have hid : (𝟙 D) ⁻¹ᵁ V = V := rfl
  have he : curveModulus V V (𝟙 D) hid (boundaryPower V n) = boundaryPower V n :=
    Subtype.ext (Scheme.IdealSheafData.comap_id _)
  have h := le_orderAt_curveModulus_boundaryPower V V (𝟙 D) hid
    (Set.range_nonempty j) x.val hx n
  rw [he] at h
  exact h

variable [Finite k]

/-- Every prescribed common ray depth is attained by an ideal sheaf modulus. -/
theorem curveRayModulus_le_boundaryPower (n : ℕ) :
    curveRayModulus c n ≤ curvePlaceModulus d j (boundaryPower V n) := by
  let _ : Algebra k T.functionField := (baseToFunctionField c).toAlgebra
  intro w
  obtain ⟨x, rfl⟩ := (E).surjective w
  by_cases hx : x.val ∈ V
  · have h := (openSourcePlaceEquiv_mem_boundary_iff d j x).not.mpr (not_not.mpr hx)
    obtain ⟨y, hy⟩ := exists_closedPointPlace_of_not_mem_openSourceBoundary d j _ h
    rw [← hy, curveRayModulus_interior]
    exact Nat.zero_le _
  · rw [curvePlaceModulus_apply, curveRayModulus, smul_apply, smul_eq_mul]
    have hm := Nat.mul_le_mul_left n ((reducedBoundary_spec c).1 ((E) x))
    rw [Nat.mul_one] at hm
    exact hm.trans ((Nat.le_succ _).trans (closedOrder_boundaryPower d j x hx n))

end HigherDimensionalClassFieldTheory.KatoSaito
