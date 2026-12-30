/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.SemilocalPatch
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Nakayama

/-! # A principal equation with prescribed value on a disjoint closed subset -/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R] [Finite (MaximalSpectrum R)] {I J : Ideal R}

open IsLocalRing

omit [Finite (MaximalSpectrum R)] in
private theorem exists_generator_at (p : Ideal R) [p.IsMaximal]
    (h : (I.map (algebraMap R (Localization.AtPrime p))).IsPrincipal) :
    ∃ a : I, I.map (algebraMap R (Localization.AtPrime p)) =
      (span {(a : R)}).map (algebraMap R (Localization.AtPrime p)) := by
  let S := Localization.AtPrime p
  let f := algebraMap R S
  obtain ⟨⟨z, hz⟩⟩ := h
  have he : I.map f = span {z} := hz
  have hm : z ∈ I.map f := he.symm ▸ mem_span_singleton_self z
  obtain ⟨⟨a, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl S).mp hm
  refine ⟨a, ?_⟩
  change I.map f = (span {(a : R)}).map f
  rw [he, map_span, Set.image_singleton]
  exact (span_singleton_mul_right_unit (IsLocalization.map_units S s) z).symm.trans
    (congrArg (fun x : S => span {x}) hs)

/-- Local generators at the closed points of a semilocal ring can be
patched to one generator of the ideal. -/
theorem isPrincipal_of_semilocal
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      (I.map (algebraMap R (Localization.AtPrime p))).IsPrincipal) : I.IsPrincipal := by
  choose a ha using fun p : MaximalSpectrum R => exists_generator_at p.asIdeal (h p.asIdeal)
  obtain ⟨x, hx, he⟩ := exists_sub_mem_maximal_mul a
  refine ⟨⟨x, le_antisymm ?_ ((span_singleton_le_iff_mem _).mpr hx)⟩⟩
  apply le_of_localization_maximal
  intro p hp
  let S := Localization.AtPrime p
  let f := algebraMap R S
  let m : MaximalSpectrum R := ⟨p, hp⟩
  have hg : I.map f = (span {(a m : R)}).map f := ha m
  have hl : span {(a m : R)} ≤ span {x} ⊔ p * I := by
    apply (span_singleton_le_iff_mem _).mpr
    have hu : x ∈ span {x} ⊔ p * I := mem_sup_left (mem_span_singleton_self x)
    have hv : x - (a m : R) ∈ span {x} ⊔ p * I := mem_sup_right (he m)
    exact (sub_sub_cancel x (a m : R)) ▸ (span {x} ⊔ p * I).sub_mem hu hv
  have hm : I.map f ≤ (span {x}).map f ⊔ (p.map f) * (I.map f) := by
    have hs := map_mono (f := f) hl
    rw [map_sup, Ideal.map_mul, ← hg] at hs
    exact hs
  apply Submodule.le_of_le_smul_of_le_jacobson (h p).fg
    (ringJacobson_eq_maximalIdeal S).ge
  rw [smul_eq_mul, ← IsLocalization.AtPrime.map_eq_maximalIdeal p]
  exact hm

/-- A locally principal closed subscheme in a semilocal scheme has one
equation, which can moreover be set equal to one modulo a disjoint ideal. -/
theorem exists_generator_congruent
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      (I.map (algebraMap R (Localization.AtPrime p))).IsPrincipal)
    (hj : IsCoprime I J) : ∃ x : R, span {x} = I ∧ x - 1 ∈ J := by
  obtain ⟨⟨a, ha⟩⟩ := isPrincipal_of_semilocal h
  have he : I = span {a} := ha
  obtain ⟨u, hu⟩ := exists_unit_mul_sub_one_mem (he ▸ hj : IsCoprime (span {a}) J)
  exact ⟨_, (span_singleton_mul_right_unit u.isUnit a).trans he.symm, hu⟩

end Ideal
