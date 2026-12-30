/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePlaceModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayBasis

/-! # Restricting ambient ideal sheaves to places of vertical curves

The coefficient at a missing place is computed in the curve's actual
valuation ring. The intersection order scales with the ambient power.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {X : Scheme.{u}} (U : X.Opens)
    {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (g : D ⟶ X) (hg : g ⁻¹ᵁ U = j.opensRange)

local notation "E" => openSourcePlaceEquiv d j
local notation "V" => j.opensRange

/-- The modulus on the function field of the original vertical curve. -/
def verticalModulus (I : Modulus U) : CurveModulus (j ≫ d) :=
  curvePlaceModulus d j (curveModulus U V g hg I)

theorem verticalModulus_anti : Antitone (verticalModulus U d j g hg) :=
  (curvePlaceModulus_anti d j).comp_monotone (curveModulus_mono U V g hg)

/-- The local congruence exponent retains the full scheme-theoretic pullback. -/
theorem verticalModulus_stalk (I : Modulus U) (x : closedPoints D) :
    (I.val.stalkIdeal (g x.val)).map (g.stalkMap x.val).hom =
      IsLocalRing.maximalIdeal (D.presheaf.stalk x.val) ^
        verticalModulus U d j g hg I ((E) x) := by
  rw [← Scheme.IdealSheafData.stalkIdeal_comap]
  exact curvePlaceModulus_stalk d j (curveModulus U V g hg I) x

open FunctionField.RayClass

theorem verticalModulus_boundaryPower (n : ℕ) :
    verticalModulus U d j g hg (boundaryPower U n) =
      (n + 1) • verticalModulus U d j g hg (boundaryPower U 0) := by
  apply Finsupp.ext
  intro t
  obtain ⟨x, rfl⟩ := (E).surjective t
  rw [smul_apply, smul_eq_mul, mul_comm]
  unfold verticalModulus
  rw [curvePlaceModulus_apply, curvePlaceModulus_apply]
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d x.val x.property
  exact orderAt_curveModulus_boundaryPower U V g hg (Set.range_nonempty j) x.val n

theorem verticalModulus_boundaryPower_pos_iff (n : ℕ) (x : closedPoints D) :
    0 < verticalModulus U d j g hg (boundaryPower U n) ((E) x) ↔ x.val ∉ Set.range j := by
  rw [verticalModulus, curvePlaceModulus_apply, closedOrder_pos_iff,
    curveModulus_boundaryPower_support]
  rfl

variable [Finite k] [SmoothOfRelativeDimension 1 (j ≫ d)]

theorem isBoundaryModulus_verticalModulus (n : ℕ) :
    IsBoundaryModulus (j ≫ d) (verticalModulus U d j g hg (boundaryPower U n)) := by
  intro t
  obtain ⟨x, rfl⟩ := (E).surjective t
  rw [← (isBoundaryModulus_reduced (j ≫ d) ((E) x)), reducedBoundary_eq d j]
  have h := openSourceBoundaryModulus_eq_zero_iff d j ((E) x)
  rw [← Nat.le_zero, ← Nat.not_lt, verticalModulus_boundaryPower_pos_iff]
  exact (not_congr (openSourcePlaceEquiv_mem_boundary_iff d j x).symm).trans h.symm

theorem le_verticalModulus_boundaryPower (n : ℕ) :
    (n + 1) • reducedBoundary (j ≫ d) ≤ verticalModulus U d j g hg (boundaryPower U n) := by
  rw [verticalModulus_boundaryPower]
  intro t
  rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul]
  apply Nat.mul_le_mul_left
  by_cases h : verticalModulus U d j g hg (boundaryPower U 0) t = 0
  · rw [h, (isBoundaryModulus_reduced (j ≫ d) t).mpr
      ((isBoundaryModulus_verticalModulus U d j g hg 0 t).mp h)]
  · exact ((reducedBoundary_spec (j ≫ d)).1 t).trans (Nat.pos_of_ne_zero h)

/-- The pulled-back powers are cofinal for the topology on this curve. -/
theorem exists_verticalModulus_condition_le (W : OpenAddSubgroup (CurveClasses (j ≫ d))) :
    ∃ n, curveRayUnits (j ≫ d) (verticalModulus U d j g hg (boundaryPower U n)) ≤
      W.toAddSubgroup := by
  obtain ⟨n, hn, hle⟩ := (hasBasis_curveRayUnits_nsmul (j ≫ d)).mem_iff.mp
    (W.isOpen.mem_nhds W.zero_mem)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨i, (curveRayUnits_antitone _ (le_verticalModulus_boundaryPower U d j g hg i)).trans
    (show curveRayUnits (j ≫ d) _ ≤ W.toAddSubgroup from hle)⟩

end HigherDimensionalClassFieldTheory.KatoSaito
