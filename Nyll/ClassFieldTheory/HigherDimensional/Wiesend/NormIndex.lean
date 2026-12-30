/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FiniteDetection
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Mathlib.Data.Set.Card
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity

/-! # Finite index of norms without a fibration hypothesis

Finite subsets of the quotient can be tested on a single curve on
which the original cover stays connected. The one-dimensional index
theorem then bounds their size by the rank of the original cover.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.ProC.OpenNormalSubgroup

namespace HigherDimensionalClassFieldTheory.Wiesend

private theorem finite_dvd_of_subgroups {T : Type*} [AddCommGroup T] {d : ℕ} (hd : 0 < d)
    (h : ∀ B : Set T, B.Finite → ∃ H : AddSubgroup T,
      B ⊆ H ∧ Finite H ∧ Nat.card H ∣ d) :
    Finite T ∧ Nat.card T ∣ d := by
  have ht : (Set.univ : Set T).Finite := by
    by_contra hi
    obtain ⟨B, _, hb, he⟩ := Set.Infinite.exists_subset_ncard_eq hi (d + 1)
    obtain ⟨H, hB, _, hH⟩ := h B hb
    have hl : B.ncard ≤ Nat.card H := Set.ncard_le_ncard hB (Set.toFinite _)
    rw [he] at hl
    exact Nat.not_succ_le_self d (hl.trans (Nat.le_of_dvd hd hH))
  obtain ⟨H, hh, hf, hH⟩ := h Set.univ ht
  have he : H = ⊤ := top_unique hh
  subst H
  rw [AddSubgroup.card_top] at hH
  exact ⟨Set.finite_univ_iff.mp ht, hH⟩

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (W : FiniteEtale X)

theorem norm_degree_ne_bot [Nonempty W.left] :
    (normSubgroup p W).map (degree p) ≠ ⊥ := by
  have : JacobsonSpace W.left := LocallyOfFiniteType.jacobsonSpace (W.hom ≫ p)
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := W.left)) isClosed_univ.isLocallyClosed
  let a : closedPoints W.left := ⟨y, hy⟩
  let b := cycles (W.hom ≫ p) (ZeroCycle.point a)
  intro he
  have hm : degree p (push (W.hom ≫ p) p W.hom rfl b) ∈
      (normSubgroup p W).map (degree p) := ⟨_, ⟨b, rfl⟩, rfl⟩
  unfold b at hm
  rw [he, AddSubgroup.mem_bot, degree_push, degree_cycles,
    ZeroCycle.degree_point] at hm
  exact (Int.natCast_pos.mpr ((W.hom ≫ p).residueDegree_pos_of_closed a)).ne' hm

local notation "N" => normSubgroup p W
local notation "Q" => Classes p ⧸ N

variable [IsIntegral X] [Smooth p] [ConnectedSpace W.left]

omit [Smooth p] [ConnectedSpace W.left] in
private theorem norm_curve_bound (C : ClosedCurve p)
    (hc : ConnectedSpace ↑(Limits.pullback W.hom C.inclusion)) (x : X) :
    ∃ H : AddSubgroup Q, ((QuotientAddGroup.mk' N).comp
      (push C.base p C.inclusion C.inclusion_base)).range ≤ H ∧ Finite H ∧
      Nat.card H ∣ W.hom.finrank x := by
  let f₀ : W.left ⟶ X := W.hom
  have : IsFiniteEtale f₀ := W.prop
  let V := (pullback C.inclusion).obj W
  have : ConnectedSpace V.left := hc
  let U := normSubgroup C.base V
  let r := push C.base p C.inclusion C.inclusion_base
  let j : V.left ⟶ W.left := Limits.pullback.fst W.hom C.inclusion
  have hj : j ≫ W.hom = V.hom ≫ C.inclusion := Limits.pullback.condition
  have : IsFinite (j ≫ W.hom) := by rw [hj]; infer_instance
  have := IsFinite.of_comp j W.hom
  have hle : U ≤ (N).comap r :=
    norm_le_comap p W C V j hj
  let f := QuotientAddGroup.map U N r hle
  have : Finite (Classes C.base ⧸ U) :=
    (CoverSequences.norm_open_finite (curve_coverSequences C.base) V).2
  refine ⟨f.range, ?_, Finite.of_surjective _ f.rangeRestrict_surjective,
    (AddSubgroup.card_range_dvd f).trans ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨QuotientAddGroup.mk' U a, rfl⟩
  let y := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  let z := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  have : ConnectedSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (ConnectedSpace V.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (V.hom ≫ C.base)
  have h : CoverSequences C.base := curve_coverSequences C.base
  have he (a : C.normalized) : V.hom.finrank a = W.hom.finrank x :=
    (Scheme.Hom.finrank_pullback_snd W.hom C.inclusion a).trans
      (f₀.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _)
  have hh := (CoverSequences.base h z).norm_index_dvd_finrank (h V.hom y) V.hom rfl
  rw [he] at hh
  exact hh

/-- Every connected finite étale cover of a positive dimensional smooth
variety has open norm group of finite index dividing its degree. -/
theorem norm_index_of_positive_dim (hd : 0 < topologicalKrullDim X) (x : X) :
    IsOpen (N : Set (Classes p)) ∧ Finite Q ∧ Nat.card Q ∣ W.hom.finrank x := by
  have ho := isOpen_normSubgroup p W
  have := QuotientAddGroup.discreteTopology ho
  have ht := quotient_torsion p N ho (norm_degree_ne_bot p W)
  let f₀ : W.left ⟶ X := W.hom
  have : IsFiniteEtale f₀ := W.prop
  have hp : 0 < f₀.finrank x := by
    rw [f₀.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace x
      (f₀ (Classical.arbitrary W.left))]
    exact f₀.one_le_finrank_map _
  refine ⟨ho, finite_dvd_of_subgroups hp ?_⟩
  intro B hB
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  obtain ⟨M, hM⟩ := exists_openNormal_connected_test f₀ z
  obtain ⟨C, hb, hc⟩ := exists_inert_detecting p (QuotientAddGroup.mk' N)
    ht QuotientAddGroup.continuous_mk hd (quotientProj M) (quotientProj_surjective M) hB
      (fun b _ ↦ QuotientAddGroup.mk'_surjective _ b)
  obtain ⟨H, he, hf, hr⟩ := norm_curve_bound p W C (hM C.inclusion hc) x
  exact ⟨H, hb.trans he, hf, hr⟩

omit [IsSeparated p] [Finite k] in
theorem projective_of_nonpositive_dim (hd : topologicalKrullDim X ≤ 0) :
    IsProjectiveMorphism p := by
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  have h : 0 ≤ topologicalKrullDim X := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension p n]
    exact Nat.cast_nonneg _
  have := isFinite_of_finiteType_of_dimension_zero k p (le_antisymm hd h)
  obtain ⟨M, _, hm⟩ := Stacks.HProjective.exists_isAmple_of_isAffine (Spec (.of k))
  exact isProjectiveMorphism_of_isFinite p M hm

/-- Norms of connected finite étale covers on every smooth variety have
finite index dividing the rank. No properness or tameness is required. -/
theorem norm_index (x : X) :
    IsOpen (N : Set (Classes p)) ∧ Finite Q ∧ Nat.card Q ∣ W.hom.finrank x := by
  by_cases hd : 0 < topologicalKrullDim X
  · exact norm_index_of_positive_dim p W hd x
  have hp := projective_of_nonpositive_dim p (le_of_not_gt hd)
  have := isProper_of_isProjectiveMorphism p hp
  have h : CoverSequences p := projective_coverSequences p hp
  obtain ⟨ho, hf⟩ := CoverSequences.norm_open_finite h W
  let f : W.left ⟶ X := W.hom
  have : IsFiniteEtale f := W.prop
  have := isIntegral_of_smooth_of_preconnectedSpace (f ≫ p)
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  have he := (CoverSequences.base h z).norm_index_dvd_finrank (h f y) f rfl
  rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ x] at he
  exact ⟨ho, hf, he⟩

end HigherDimensionalClassFieldTheory.Wiesend
