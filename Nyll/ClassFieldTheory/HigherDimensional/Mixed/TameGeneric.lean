/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameData

/-! # Generic wild inertia and the tame quotient of a normalized curve -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.ProC.OpenNormalSubgroup

attribute [local instance] isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion smoothOpenCurve

namespace TameCurveQuotient

variable {T : Scheme.{u}} [IsIntegral T]

private theorem point_refl {K : Type u} [Field K] (x : Spec (.of K) ⟶ T)
    (N : OpenNormalSubgroup π₁ᵉᵗ(Spec.algebraMap K (SeparableClosure K) ≫ x)) :
    (pointSubgroup N x (Iso.refl _)).toSubgroup = N.toSubgroup.comap
      (fieldSourceAbsoluteGaloisHom K (SeparableClosure K) x).toMonoidHom := by
  ext σ
  let F := fieldSourceAbsoluteGaloisHom K (SeparableClosure K) x
  let t := Iso.refl (fiber (Spec.algebraMap K (SeparableClosure K) ≫ x))
  have he : t.conjAut (F σ) = F σ := by
    apply Aut.ext
    rw [Iso.conjAut_apply]
    simp only [t, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  change t.conjAut (F σ) ∈ N ↔ F σ ∈ N
  rw [he]

local notation "F" => T.functionField
local notation "L" => SeparableClosure F
local notation "η" => T.genericExtensionMorphism L
local notation "a₀" => T.fromSpecStalk (genericPoint T)

/-- At every point of a smooth partial completion, the wild subgroup
acts trivially on the given quotient. -/
theorem boundary {N : OpenNormalSubgroup π₁ᵉᵗ(η)} (h : TameCurveQuotient N)
    {k : Type u} [Field k] [Finite k] {B : Scheme.{u}} [IsIntegral B]
    (d : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (j : T ⟶ B) [IsOpenImmersion j] [IsCurve k (j ≫ d)] (v : closedPoints B) :
    (localWildImage d j v).map (fieldSourceAbsoluteGaloisHom F L a₀).toMonoidHom ≤
      N.toSubgroup := by
  have hv := h.geometric d j a₀ (Iso.refl _) v
  exact Subgroup.map_le_iff_le_comap.mpr (hv.trans (point_refl (K := F) a₀ N).le)

/-- On the chosen model this gives the usual tame fundamental group
condition, and also its relative variant for an arithmetic base. -/
theorem tameStabilizer (m : CurveModel T) {N : OpenNormalSubgroup π₁ᵉᵗ(m.generic)}
    (h : TameCurveQuotient N) {R : Scheme.{u}} (g : T ⟶ R) :
    m.TameStabilizer g N.toSubgroup := by
  cases m with
  | horizontal K i =>
    intro v _
    have hv := h.arithmetic K (Arithmetic.genericSource K i) (Iso.refl _) v
    exact Arithmetic.TameAt.mono K v hv (point_refl (Arithmetic.genericSource K i) N).le
  | vertical v c =>
    intro γ hγ
    obtain ⟨B, _, d, _, _, j, _, hj, hjγ⟩ := hγ
    have : IsCurve (PrimeField v) (j ≫ d) := by rw [hj]; infer_instance
    have hk : (tameProjection d j η).toMonoidHom.ker ≤ (quotientProj N).toMonoidHom.ker := by
      refine le_trans (tameProjection_ker d j).le ?_
      apply (boundaryWildKernel_le_ker_iff (PrimeField v) F L d j a₀ _).mpr
      intro x hx _ δ hδ
      apply quotientProj_eq_one_iff.mpr
      rw [← absoluteNormalizationWildImageAt_map] at hδ
      exact h.boundary d j ⟨x, mem_closedPoints_iff.mpr hx⟩ hδ
    exact quotientProj_eq_one_iff.mp (hk hjγ)

end TameCurveQuotient

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
