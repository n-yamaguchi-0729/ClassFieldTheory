/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularParameters
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Nakayama

/-! # Cutting regular local rings along a prescribed regular curve -/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] {n : ℕ} {I J P Q : Ideal R}

/-- A regular local closed subscheme of the given dimension. -/
def RegularSection (I : Ideal R) (n : ℕ) : Prop :=
  IsRegularLocalRing (R ⧸ I) ∧ ringKrullDim (R ⧸ I) = (n : WithBot ℕ∞)

theorem RegularSection.ne_top (h : RegularSection I n) : I ≠ ⊤ := by
  have := h.1
  exact Ideal.Quotient.nontrivial_iff.mp inferInstance

theorem RegularSection.isPrime (h : RegularSection I n) : I.IsPrime := by
  have := h.1
  exact (Ideal.Quotient.isDomain_iff_prime I).mp (isDomain _)

theorem regularSection_bot [IsRegularLocalRing R] (hd : ringKrullDim R = n) :
    RegularSection (⊥ : Ideal R) n := by
  let e := RingEquiv.quotientBot R
  exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, (ringKrullDim_eq_of_ringEquiv e).trans hd⟩

variable [IsLocalRing R]

theorem RegularSection.le_maximalIdeal (h : RegularSection I n) : I ≤ maximalIdeal R :=
  IsLocalRing.le_maximalIdeal h.ne_top

/-- A regular curve has a single remaining local parameter. -/
theorem RegularSection.curve_parameter (h : RegularSection P 1) :
    ∃ t : R, Ideal.span {t} ⊔ P = maximalIdeal R := by
  obtain ⟨hr, hd⟩ := h
  rw [Nat.cast_one] at hd
  obtain ⟨_, _⟩ := ((isDiscreteValuationRing_tfae (R ⧸ P)).out 3 1).mp (And.intro hr hd)
  let f := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective f hf
  obtain ⟨⟨a, ha⟩⟩ := (inferInstance : (maximalIdeal (R ⧸ P)).IsPrincipal)
  obtain ⟨t, rfl⟩ := hf a
  refine ⟨t, ?_⟩
  have he : (Ideal.span {t}).map f = maximalIdeal (R ⧸ P) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact ha.symm
  have h' := congrArg (Ideal.comap f) he
  rw [Ideal.comap_map_of_surjective f hf, maximalIdeal_comap, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker] at h'
  exact h'

/-- The condition on the tangent direction is expressed in the original
local ring, so it can be strengthened by increasing the ideal. -/
theorem RegularSection.cut (h : RegularSection I (n + 1)) {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2 ⊔ I) :
    RegularSection (I ⊔ Ideal.span {x}) n := by
  obtain ⟨hr, hd⟩ := h
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective f hf
  have hm : f x ∈ maximalIdeal (R ⧸ I) := by
    rw [← Ideal.mem_comap, maximalIdeal_comap]
    exact hx
  have hn : f x ∉ maximalIdeal (R ⧸ I) ^ 2 := by
    rw [← map_maximalIdeal_of_surjective f hf, ← Ideal.map_pow]
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact hx'
  have := Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton hm hn
  have : IsDomain (R ⧸ I) := isDomain _
  have hd' : ringKrullDim ((R ⧸ I) ⧸ Ideal.span {f x}) = n := by
    apply ENat.WithBot.add_one_cancel.mp
    rw [ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (x := f x)
        (fun he => hn (by rw [he]; exact Submodule.zero_mem _))) hm, hd, Nat.cast_succ]
  have he : (Ideal.span {x}).map f = Ideal.span {f x} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e : ((R ⧸ I) ⧸ Ideal.span {f x}) ≃+* R ⧸ I ⊔ Ideal.span {x} :=
    (Ideal.quotEquivOfEq he.symm).trans (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x}))
  exact ⟨IsRegularLocalRing.of_ringEquiv e, (ringKrullDim_eq_of_ringEquiv e.symm).trans hd'⟩

end IsRegularLocalRing
