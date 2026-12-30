/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularSection
import Mathlib.RingTheory.Nakayama

/-! # Taking independent parameters from regular curve ideals -/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] {n : ℕ} {I J P Q : Ideal R}

variable [IsLocalRing R]

/-- A regular curve supplies a nonzero normal equation on every regular
section of dimension at least two, even if the section does not contain it. -/
theorem RegularSection.exists_curve_direction (h : RegularSection I n) (hn : 1 < n)
    (hp : RegularSection P 1) : ∃ x ∈ P, x ∉ maximalIdeal R ^ 2 ⊔ I := by
  obtain ⟨hr, hd⟩ := h
  obtain ⟨t, ht⟩ := hp.curve_parameter
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let m := maximalIdeal (R ⧸ I)
  let T := Ideal.span ({f t} : Set (R ⧸ I))
  have he : m = T ⊔ P.map f := by
    change maximalIdeal (R ⧸ I) = _
    rw [← map_maximalIdeal_of_surjective f hf, ← ht, Ideal.map_sup,
      Ideal.map_span, Set.image_singleton]
  by_contra! h
  have hP : P.map f ≤ m ^ 2 := by
    apply Ideal.map_le_iff_le_comap.mpr
    unfold m
    rw [← map_maximalIdeal_of_surjective f hf, ← Ideal.map_pow,
      Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact fun x hx => h x hx
  have hle : m ≤ T := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (ringJacobson_eq_maximalIdeal (R ⧸ I)).ge
    rw [smul_eq_mul, ← pow_two]
    exact he.le.trans (sup_le_sup le_rfl hP)
  have hm : m = T := hle.antisymm (he.ge.trans' le_sup_left)
  have h1 : m.spanFinrank ≤ 1 := by
    rw [hm]
    simpa only [Set.ncard_singleton] using
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton (f t))
  have ht' := spanFinrank_maximalIdeal (R := R ⧸ I)
  rw [hd] at ht'
  exact hn.not_ge ((show n = m.spanFinrank by exact_mod_cast ht'.symm).le.trans h1)

end IsRegularLocalRing
