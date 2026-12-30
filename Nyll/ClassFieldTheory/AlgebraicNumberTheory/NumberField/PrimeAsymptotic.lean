/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.PrimeSeries

/-! # Prime series on cofinite subsets and reindexings -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace ArithmeticDensity

variable {X Y : Type*} (q : X → ℕ)

/-- The prime ideal asymptotic in a form invariant under deleting
finitely many points. -/
structure PrimeAsymptotic : Prop where
  /-- Cardinality of each finite residue field. -/
  two_le : ∀ x, 2 ≤ q x
  /-- Absolute convergence of the series near the pole on the right. -/
  summable : ∀ᶠ s in 𝓝[>] 1, Summable (fun x ↦ term s (q x))
  /-- Uniform control of contributions of higher residue degree. -/
  square : Summable (fun x ↦ term 2 (q x))
  /-- Leading coefficient of the logarithmic singularity. -/
  limit : Tendsto (fun s ↦ (∑' x, term s (q x)) / scale s) (𝓝[>] 1) (𝓝 1)

namespace PrimeAsymptotic

open NumberField IsDedekindDomain

theorem integerRing (K : Type*) [Field K] [NumberField K] :
    PrimeAsymptotic (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) :=
  ⟨absNorm_two_le K, summable_primes K, summable_primes_two K, tendsto_primes K⟩

variable {q} (h : PrimeAsymptotic q)

include h

theorem of_equiv {r : Y → ℕ} (e : X ≃ Y) (he : ∀ x, r (e x) = q x) :
    PrimeAsymptotic r := by
  have he' : q = r ∘ e := (funext he).symm
  subst q
  refine ⟨fun y ↦ ?_, ?_, e.summable_iff.mp h.square, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact h.two_le x
  · filter_upwards [h.summable] with s hs
    exact e.summable_iff.mp hs
  · apply h.limit.congr'
    filter_upwards with s
    exact congrArg (· / scale s) (e.tsum_eq (fun y ↦ term s (r y)))

theorem cofinite (U : Set X) (hu : Uᶜ.Finite) :
    PrimeAsymptotic (fun x : U ↦ q x.val) := by
  refine ⟨fun x ↦ h.two_le x.val, ?_, h.square.subtype (· ∈ U), ?_⟩
  · filter_upwards [h.summable] with s hs
    exact hs.subtype (· ∈ U)
  · have := hu.to_subtype
    let _ := Fintype.ofFinite (↥(Uᶜ : Set X))
    refine tendsto_div_scale_of_bounded (C := ∑' _ : ↥(Uᶜ : Set X), (1 : ℝ) / 2) h.limit ?_
    filter_upwards [h.summable, self_mem_nhdsWithin] with s hs hs'
    rw [← hs.tsum_subtype_add_tsum_subtype_compl U, add_sub_cancel_left]
    exact ⟨tsum_nonneg fun _ ↦ term_nonneg _ _, (hs.subtype _).tsum_le_tsum
      (fun x ↦ term_le_half (le_of_lt hs') (h.two_le x.val)) Summable.of_finite⟩

end PrimeAsymptotic

end ArithmeticDensity
