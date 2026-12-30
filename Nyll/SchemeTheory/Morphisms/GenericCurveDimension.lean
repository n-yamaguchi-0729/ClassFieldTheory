/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.QuasiFiniteImage
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # A smooth open curve in the generic fibre of a compactification -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {U X S : Scheme.{u}} [IsIntegral S] [IsIntegral X] [Nonempty U]
    (p : X ⟶ S) [LocallyOfFiniteType p] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    [SmoothOfRelativeDimension 1 (j ≫ p)]

include j in
/-- The generic fibre of an integral compactification of a family of smooth
curves has dimension one, without a geometric connectedness hypothesis. -/
theorem generic_fiber_dimension_of_smooth_open :
    topologicalKrullDim (p.fiber (genericPoint S)) = 1 := by
  have : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have : IsDominant (j ≫ p) := ⟨(j ≫ p).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant p := IsDominant.of_comp j p
  let η := genericPoint S
  let q := p.fiberToSpecResidueField η
  let a := p.fiberι η
  let i := pullback.snd j a
  have : IsIntegral (p.fiber η) := isIntegral_fiber_genericPoint p
  have : Nonempty ↥(pullback j a) := by
    have hd : Dense (Set.range a) := IsDominant.denseRange
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hd.exists_mem_open j.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _)
    have hm : v ∈ Set.range i := by
      unfold i
      rw [Scheme.Pullback.range_snd]
      exact hv
    exact hm.nonempty
  have := isIntegral_of_isOpenImmersion i
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have h : IsPullback a q p (S.fromSpecResidueField η) := .of_hasPullback _ _
  have h' := (IsPullback.of_hasPullback j a).paste_vert h
  have : SmoothOfRelativeDimension 1 (i ≫ q) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) h' inferInstance
  rw [topologicalKrullDim_eq_of_dominant_quasiFinite (k := S.residueField η) q i]
  simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (k := S.residueField η) (i ≫ q) 1

end AlgebraicGeometry
