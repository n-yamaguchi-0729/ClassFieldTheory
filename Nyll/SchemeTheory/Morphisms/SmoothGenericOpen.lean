/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre

/-! # Spreading smoothness of a proper generic fibre -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {X S T : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]

/-- Properness makes the image of the nonsmooth locus closed.
The input can be an arbitrary realization of the generic fibre. -/
theorem exists_smooth_open_of_generic_square (p : X ⟶ S) [IsProper p]
    (i : T ⟶ X) (q : T ⟶ Spec (S.residueField (genericPoint S))) [Smooth q]
    (h : IsPullback i q p (S.fromSpecResidueField (genericPoint S))) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧ Smooth (pullback.snd p U.ι) := by
  have he := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback h (Or.inr inferInstance)
  rw [Scheme.Hom.smoothLocus_eq_top] at he
  let A := p '' ((p.smoothLocus : Set X)ᶜ)
  have ha : IsClosed A := p.isClosedMap _ p.smoothLocus.isOpen.isClosed_compl
  have hη : genericPoint S ∈ Aᶜ := by
    rintro ⟨x, hx, hxη⟩
    obtain ⟨v, hv⟩ : x ∈ Set.range (pullback.fst p (S.fromSpecResidueField (genericPoint S))) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨default, (Scheme.fromSpecResidueField_apply _ _).trans hxη.symm⟩
    let y := h.isoPullback.inv v
    have hy : i y = x := by
      change i (h.isoPullback.inv v) = _
      rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hv]
    have hm : y ∈ i ⁻¹ᵁ p.smoothLocus := he ▸ trivial
    exact hx (hy ▸ show i y ∈ p.smoothLocus from hm)
  obtain ⟨_, ⟨V, hu, rfl⟩, hηU, hU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hη ha.isOpen_compl
  let U : S.Opens := V
  refine ⟨U, hηU, hu, ?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,
    Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (IsPullback.of_hasPullback p U.ι)
      (Or.inr inferInstance)]
  apply top_unique
  intro x _
  by_contra hx
  apply hU (pullback.snd p U.ι x).property
  refine ⟨pullback.fst p U.ι x, hx, ?_⟩
  change p (pullback.fst p U.ι x) = U.ι (pullback.snd p U.ι x)
  rw [← Scheme.Hom.comp_apply, pullback.condition]
  rfl

end AlgebraicGeometry
