/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Basic
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Affine

/-!
# Congruences and bounded denominators

Affine substitutions impose congruences on integral parameters. A single
common denominator for a family of specializations can also be removed.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ι : Type} [Finite ι]

/-- Prescribe a separate arithmetic progression in each coordinate. -/
theorem IsHilbertianOver.exists_mem_affine (h : IsHilbertianOver R K)
    {t : Set (ι → K)} (ht : t ∈ hilbertFilter K ι)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (d : ι → K) :
    ∃ a : ι → R, (fun i => c i * algebraMap R K (a i) + d i) ∈ t :=
  h.exists_mem_of_tendsto (tendsto_hilbertFilter_affine hc d) ht

/-- Every Hilbert set meets any prescribed product of nonzero ideal
cosets in the parameter ring if the ring embeds in the field. -/
theorem IsHilbertianOver.exists_mem_congruent (h : IsHilbertianOver R K)
    (hi : Function.Injective (algebraMap R K))
    {t : Set (ι → K)} (ht : t ∈ hilbertFilter K ι)
    {I : ι → Ideal R} (hI : ∀ i, I i ≠ ⊥) (d : ι → R) :
    ∃ a : ι → R, algebraMap R K ∘ a ∈ t ∧ ∀ i, a i - d i ∈ I i := by
  choose c hmem hc using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hI i)
  obtain ⟨a, ha⟩ := h.exists_mem_affine ht
    (fun i => (map_ne_zero_iff _ hi).mpr (hc i)) (algebraMap R K ∘ d)
  refine ⟨fun i => c i * a i + d i, ?_, fun i => ?_⟩
  · simpa only [Function.comp_def, map_add, map_mul] using ha
  · rw [add_sub_cancel_right]
    exact Ideal.mul_mem_right _ _ (hmem i)

/-- If there is a fixed common denominator for all specializations,
one can find specializations in the ring itself. -/
theorem isHilbertianOver_of_bounded_denominators {d : K} (hd : d ≠ 0)
    (h : ∀ (σ : Type) [Finite σ] (t : Set (σ → K)), t ∈ hilbertFilter K σ →
      ∃ a ∈ t, ∀ i, d * a i ∈ Set.range (algebraMap R K)) :
    IsHilbertianOver R K := by
  intro σ _ s q hq hs
  have ht := tendsto_hilbertFilter_affine (fun _ : σ => hd) (fun _ => 0)
  obtain ⟨a, ha, he⟩ := h σ _ (tendsto_def.mp ht _ (hilbertSet_mem_hilbertFilter hq hs))
  choose b hb using he
  refine ⟨b, ?_⟩
  change (fun i => d * a i + 0) ∈ hilbertSet s q at ha
  simpa only [Function.comp_def, hb, add_zero] using ha

end HilbertianFields
