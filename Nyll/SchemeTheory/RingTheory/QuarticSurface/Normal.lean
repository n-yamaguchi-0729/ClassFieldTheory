/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Chart
public import Nyll.SchemeTheory.RingTheory.QuarticSurface.ReducedSection
import Nyll.SchemeTheory.RingTheory.RadicalLocalization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Normality of the surface via its rational chart -/

@[expose] public section

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Algebra.QuarticSurface

theorem parametrize_injective : Function.Injective parametrize := by
  have h : Submonoid.powers y ≤ Coord⁰ := by
    rintro _ ⟨n, rfl⟩
    exact pow_mem y_regular n
  intro a b he
  apply IsLocalization.injective Chart h
  rw [← ratios_comp_parametrize, RingHom.comp_apply, RingHom.comp_apply, he]

theorem isDomain : IsDomain Coord :=
  Function.Injective.isDomain parametrize parametrize_injective

theorem ratios_injective : Function.Injective ratios := by
  let T := Localization.Away scale
  let c := algebraMap Plane T
  have hu : IsUnit ((c.comp parametrize) y) := by
    rw [RingHom.comp_apply, parametrize_y]
    exact IsLocalization.Away.algebraMap_isUnit (S := T) scale
  let b : Chart →+* T := IsLocalization.Away.lift y hu
  have he (a) : b (algebraMap Coord Chart a) = c (parametrize a) :=
    IsLocalization.Away.lift_eq y hu a
  have hs : b.comp ratios = c := by
    have hunit : IsUnit (c scale) := IsLocalization.Away.algebraMap_isUnit (S := T) scale
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · apply hunit.mul_left_cancel
        have h := congrArg b ratios_mul_z
        rw [map_mul, he, he, parametrize_y, parametrize_z, map_mul] at h
        exact h
    · apply hunit.mul_left_cancel
      have h := congrArg b ratios_mul_x
      rw [map_mul, he, he, parametrize_y, parametrize_x, map_mul] at h
      exact h
  intro u v huv
  apply IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors scale_ne_zero)
  change c u = c v
  rw [← hs, RingHom.comp_apply, RingHom.comp_apply, huv]

theorem isIntegrallyClosed : IsIntegrallyClosed Coord := by
  have := isDomain
  let : Algebra Plane Chart := ratios.toAlgebra
  have : IsLocalization.Away scale Chart := by
    apply IsLocalization.Away.mk scale
    · change IsUnit (ratios scale)
      rw [ratios_scale]
      exact IsLocalization.Away.algebraMap_isUnit (S := Chart) y
    · intro a
      obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj y a
      refine ⟨n, parametrize b, ?_⟩
      change a * ratios scale ^ n = ratios (parametrize b)
      rw [ratios_scale, hb]
      exact (RingHom.congr_fun ratios_comp_parametrize b).symm
    · intro a b h
      refine ⟨0, ?_⟩
      rw [ratios_injective h]
  have : IsIntegrallyClosed Chart := isIntegrallyClosed_of_isLocalization Chart
    (Submonoid.powers scale) (powers_le_nonZeroDivisors_of_noZeroDivisors scale_ne_zero)
  exact IsIntegrallyClosed.of_radical_away y_radical (nonZeroDivisors.ne_zero y_regular) Chart

end Algebra.QuarticSurface
