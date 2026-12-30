/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ClosedFibreSpreading
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IrreducibleOfDominant

/-! # Spreading a pointed smooth connected fibre over an open neighbourhood -/

public section

universe u

open CategoryTheory CategoryTheory.Limits Topology

namespace AlgebraicGeometry

/-- For an open and closed map to a preconnected space, a single preconnected
fibre suffices. Every nonempty clopen subset meets that fibre. -/
theorem preconnectedSpace_of_isOpenMap_of_isClosedMap_of_fiber
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [PreconnectedSpace B]
    (f : A → B) (ho : IsOpenMap f) (hc : IsClosedMap f) (s : B)
    (hs : _root_.IsPreconnected (f ⁻¹' {s})) : PreconnectedSpace A := by
  have meet (U : Set A) (hU : IsClopen U) (h : U.Nonempty) :
      (f ⁻¹' {s} ∩ U).Nonempty := by
    have hu : IsClopen (f '' U) := ⟨hc _ hU.isClosed, ho _ hU.isOpen⟩
    obtain ⟨a, ha, hfa⟩ : s ∈ f '' U := by rw [hu.eq_univ (h.image f)]; trivial
    exact ⟨a, hfa, ha⟩
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  rcases U.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  right
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_contra hx
  obtain ⟨a, ha, hna⟩ := meet Uᶜ hU.compl ⟨x, hx⟩
  exact hna (hs.subset_isClopen hU (meet U hU h) ha)

private theorem exists_smooth_integral_neighbourhood
    {k : Type u} [Field k] {T Y : Scheme.{u}} (τ : T ⟶ Spec (.of k))
    [IsIntegral T] [Smooth τ] (π : Y ⟶ T) [IsProper π]
    [LocallyOfFinitePresentation π] (σ : T ⟶ Y) (hσ : σ ≫ π = 𝟙 T)
    (s : T) (hc : _root_.IsPreconnected (π.base ⁻¹' {s})) (n : ℕ)
    (hs : ∀ y : Y, π y = s → y ∈ π.smoothLocus ∧
      topologicalKrullDimAt (π.fiber (π y)) (π.asFiber y) = (n : WithBot ℕ∞)) :
    ∃ W : T.Opens, IsAffineOpen W ∧ s ∈ W ∧
      IsIntegral (pullback π W.ι) ∧ SmoothOfRelativeDimension n (pullback.snd π W.ι) ∧
      ∃ σ' : W.toScheme ⟶ pullback π W.ι, σ' ≫ pullback.snd π W.ι = 𝟙 _ ∧
        σ' ≫ pullback.fst π W.ι = W.ι ≫ σ := by
  let G := {y : Y | y ∈ π.smoothLocus ∧
    topologicalKrullDimAt (π.fiber (π y)) (π.asFiber y) = (n : WithBot ℕ∞)}
  have hG : IsOpen G := isOpen_setOf_mem_smoothLocus_fiberDimensionAt_eq π n
  have hO := (π.isClosedMap _ hG.isClosed_compl).isOpen_compl
  have hsO : s ∈ (π.base '' Gᶜ)ᶜ := by
    rintro ⟨y, hy, hys⟩
    exact hy (hs y hys)
  let O : T.Opens := ⟨(π.base '' Gᶜ)ᶜ, hO⟩
  obtain ⟨W, hW, hsW, hWO⟩ := exists_isAffineOpen_mem_and_subset (show s ∈ O from hsO)
  let ε := pullback.fst π W.ι
  let q := pullback.snd π W.ι
  have hP : IsPullback ε q π W.ι := IsPullback.of_hasPullback _ _
  have he : ∀ y, ε y ∈ G := by
    intro y
    have hym : π (ε y) ∈ (W : Set T) := by
      rw [← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply]
      exact (Scheme.Opens.range_ι W).le ⟨_, rfl⟩
    by_contra hy
    exact hWO hym ⟨ε y, hy, rfl⟩
  have : Smooth q := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,
      Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hP (Or.inr inferInstance)]
    exact eq_top_iff.2 fun y _ ↦ (he y).1
  have hn : SmoothOfRelativeDimension n q := by
    refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq q n fun y ↦ ?_
    rw [fiberDimensionAt_eq_of_open_square ε π q W.ι hP.w y]
    exact (he y).2
  let t : W.toScheme := ⟨s, hsW⟩
  have : Nonempty W := ⟨t⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let σ' : W.toScheme ⟶ pullback π W.ι :=
    pullback.lift (W.ι ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hσ' : σ' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hf : _root_.IsPreconnected (q.base ⁻¹' {t}) := by
    have heq : q.base ⁻¹' {t} = ε.base ⁻¹' (π.base ⁻¹' {s}) := by
      ext y
      change q y = t ↔ π (ε y) = W.ι t
      rw [← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply,
        W.ι.isOpenEmbedding.injective.eq_iff]
    rw [heq]
    refine hc.preimage_of_isOpenMap ε.isOpenEmbedding.injective ε.isOpenEmbedding.isOpenMap ?_
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact Set.preimage_mono (Set.singleton_subset_iff.2 hsW)
  have : PreconnectedSpace ↥(pullback π W.ι) :=
    preconnectedSpace_of_isOpenMap_of_isClosedMap_of_fiber q.base q.isOpenMap q.isClosedMap t hf
  have : Nonempty ↥(pullback π W.ι) := ⟨σ' t⟩
  have : IsIntegral (pullback π W.ι) := isIntegral_of_smooth_of_preconnectedSpace
    (q ≫ W.ι ≫ τ)
  exact ⟨W, hW, hsW, inferInstance, hn, σ', hσ', pullback.lift_fst _ _ _⟩

/-- A smooth proper family with integral total space and a section over a
normal integral base has geometrically integral fibres. The section gives
the constant field of the generic fibre in Stein factorization. -/
theorem geometricallyIntegral_of_smooth_of_isIntegral_of_section
    {Y T : Scheme.{u}} [IsIntegral Y] [IsIntegral T] [IsNormal T] (π : Y ⟶ T)
    [IsProper π] [Smooth π] (σ : T ⟶ Y) (hσ : σ ≫ π = 𝟙 T) :
    GeometricallyIntegral π := by
  have hd : DenseRange π.base := Function.Surjective.denseRange fun t ↦
    ⟨σ t, by rw [← Scheme.Hom.comp_apply, hσ]; rfl⟩
  let η := genericPoint T
  have : IrreducibleSpace (π.fiber η) :=
    π.irreducibleSpace_fiber_of_denseRange hd (genericPoint_spec T)
  let q : π.fiber η ⟶ Spec (.of (T.residueField η)) := π.fiberToSpecResidueField η
  have : Smooth q := inferInstanceAs (Smooth (pullback.snd π (T.fromSpecResidueField η)))
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd π (T.fromSpecResidueField η)))
  have : IsIntegral (π.fiber η) := isIntegral_of_smooth_of_preconnectedSpace q
  let σ' : Spec (T.residueField η) ⟶ π.fiber η :=
    pullback.lift (T.fromSpecResidueField η ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hσ' : σ' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hg : ∀ y : Y, y ∈ genericPoints Y → π y = genericPoint T := by
    intro y hy
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hy
    rw [hy]
    exact π.base_genericPoint_eq_of_denseRange hd (genericPoint_spec T)
  have : GeometricallyConnected π :=
    Stacks.SteinFactorization.geometricallyConnected_of_isNormal π hg
      (isIso_globalSections_of_isIntegral_of_section (T.residueField η) q σ' hσ')
  exact Smooth.geometricallyIntegral_of_geometricallyConnected π

/-- A projective family with a section, smooth of relative dimension `n`
along one preconnected fibre, spreads to a smooth projective family of
geometrically integral varieties over an affine open about that point. -/
theorem exists_smooth_geometricallyIntegral_neighbourhood
    {k : Type u} [Field k] {T Y : Scheme.{u}} (τ : T ⟶ Spec (.of k))
    [IsIntegral T] [IsNormal T] [Smooth τ] (π : Y ⟶ T) (hp : IsProjectiveMorphism π)
    [LocallyOfFinitePresentation π] (σ : T ⟶ Y) (hσ : σ ≫ π = 𝟙 T)
    (s : T) (hc : _root_.IsPreconnected (π.base ⁻¹' {s})) (n : ℕ)
    (hs : ∀ y : Y, π y = s → y ∈ π.smoothLocus ∧
      topologicalKrullDimAt (π.fiber (π y)) (π.asFiber y) = (n : WithBot ℕ∞)) :
    ∃ W : T.Opens, IsAffineOpen W ∧ s ∈ W ∧
      IsIntegral (pullback π W.ι) ∧ SmoothOfRelativeDimension n (pullback.snd π W.ι) ∧
      GeometricallyIntegral (pullback.snd π W.ι) ∧
      ∃ σ' : W.toScheme ⟶ pullback π W.ι, σ' ≫ pullback.snd π W.ι = 𝟙 _ ∧
        σ' ≫ pullback.fst π W.ι = W.ι ≫ σ := by
  have : IsProper π := isProper_of_isProjectiveMorphism π hp
  obtain ⟨W, hW, hsW, hY, hn, σ', hσ', he⟩ :=
    exists_smooth_integral_neighbourhood τ π σ hσ s hc n hs
  have : Nonempty W.toScheme := ⟨⟨s, hsW⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal W.toScheme := isNormal_of_isOpenImmersion W.ι
  have : Smooth (pullback.snd π W.ι) := SmoothOfRelativeDimension.smooth n _
  exact ⟨W, hW, hsW, hY, hn, geometricallyIntegral_of_smooth_of_isIntegral_of_section
    (pullback.snd π W.ι) σ' hσ', σ', hσ', he⟩

end AlgebraicGeometry
