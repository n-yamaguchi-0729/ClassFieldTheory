/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.NormalizedFamily
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-! # Lifting generic points after Frobenius and an étale change -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [Fintype k] {D S : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] (p : D ⟶ S) [IsProper p]

/-- A prescribed open of a proper family of generic dimension at most one
which meets the generic fibre admits a multisection after Frobenius.
The new base is still smooth over the original finite field. -/
theorem exists_frobenius_multisection
    (hd : topologicalKrullDim (p.fiber (genericPoint S)) ≤ 1)
    (U : D.Opens) (hU : genericPoint S ∈ p '' (U : Set D)) :
    ∃ (n : ℕ) (B : Scheme.{u}) (b : B ⟶ S) (s : B ⟶ D),
      IsIntegral B ∧ IsAffine B ∧ Etale b ∧ s ≫ p = b ≫ r.frobeniusPower n ∧
      Set.range s ⊆ U := by
  obtain ⟨x, hx, he⟩ := hU
  obtain ⟨n, V, hV, _, _⟩ := exists_frobenius_normalized_family r p hd
  let F := r.frobeniusPower n
  let f := pullback.snd p F
  let a := pullback.fst p F
  let ν := normalizationOverField k (f ≫ r)
  have : Surjective ν := Scheme.surjective_normalization _ _
  let g := pullback.snd (ν ≫ f) V.ι
  let i := pullback.fst (ν ≫ f) V.ι ≫ ν ≫ a
  have hi : i ≫ p = g ≫ V.ι ≫ F := by
    unfold i a g F
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc ν,
      ← Category.assoc, pullback.condition, Category.assoc]
  let W := i ⁻¹ᵁ U
  obtain ⟨y, hy, hy'⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := F)
    x (genericPoint S) (he.trans (r.frobeniusPower_apply n _).symm)
  obtain ⟨z, hz⟩ := ν.surjective y
  have hz' : (ν ≫ f) z = V.ι ⟨genericPoint S, hV⟩ := by
    rw [Scheme.Hom.comp_apply, hz]
    exact hy'
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hz'
  have hwi : i w = x := by
    unfold i
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw, hz]
    exact hy
  have : Nonempty W.toScheme := ⟨⟨w, show i w ∈ U from hwi.symm ▸ hx⟩⟩
  obtain ⟨T, h, hh⟩ := exists_etaleNeighborhood_lift_of_smooth (W.ι ≫ g ≫ V.ι)
    ((W.ι ≫ g ≫ V.ι) (Classical.arbitrary W.toScheme)) (Set.mem_range_self _)
  obtain ⟨B, _, ha, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd (T.toBase ≫ r) T.point
  refine ⟨n, B.toScheme, B.ι ≫ T.toBase, B.ι ≫ h ≫ W.ι ≫ i, inferInstance, ha,
    inferInstance, ?_, ?_⟩
  · simp only [Category.assoc, hi, ← hh, F]
  · rintro _ ⟨y, rfl⟩
    exact (h (B.ι y)).property

/-- Pick a point in a locally closed subset of a relative curve over
the generic point and keep the multisection inside that subset. -/
theorem exists_frobenius_multisection_closed [SmoothOfRelativeDimension 1 p]
    (Z : Set D) (hZ : IsClosed Z) (U : D.Opens)
    (hU : genericPoint S ∈ p '' (Z ∩ (U : Set D))) :
    ∃ (n : ℕ) (B : Scheme.{u}) (b : B ⟶ S) (s : B ⟶ D),
      IsIntegral B ∧ IsAffine B ∧ Etale b ∧ s ≫ p = b ≫ r.frobeniusPower n ∧
      Set.range s ⊆ Z ∩ (U : Set D) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZ⟩ : Closeds D)
  let i := I.subschemeι
  let η := genericPoint S
  have h : topologicalKrullDim ((i ≫ p).fiber η) ≤ 1 := by
    have hh := (IsPullback.of_hasPullback (i ≫ p) (S.fromSpecResidueField η)).of_bot'
      (IsPullback.of_hasPullback p (S.fromSpecResidueField η))
    have h' : ∃ l : (i ≫ p).fiber η ⟶ p.fiber η, IsClosedImmersion l :=
      ⟨_, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hh inferInstance⟩
    obtain ⟨l, _⟩ := h'
    exact l.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans
      (SmoothOfRelativeDimension.topologicalKrullDim_le (K := S.residueField η)
        (pullback.snd p (S.fromSpecResidueField η)) 1)
  obtain ⟨x, ⟨hx, hx'⟩, he⟩ := hU
  have hv : η ∈ (i ≫ p) '' (i ⁻¹ᵁ U : Set I.subscheme) := ⟨⟨x, hx⟩, hx', he⟩
  obtain ⟨n, B, b, s, _, _, _, hs, hr⟩ :=
    exists_frobenius_multisection r (i ≫ p) h (i ⁻¹ᵁ U) hv
  refine ⟨n, B, b, s ≫ i, inferInstance, inferInstance, inferInstance,
    (Category.assoc _ _ _).trans hs, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨(s a).property, hr (Set.mem_range_self a)⟩

end AlgebraicGeometry
