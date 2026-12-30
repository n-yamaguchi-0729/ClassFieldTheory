/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Nyll.SchemeTheory.RingTheory.CurveCovers.AffinePair

/-! # Clearing poles between reciprocal normal affine charts -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S F : Type*} [Field k] [CommRing S] [Field F] [Algebra k S] [Algebra k F]
  [Algebra k[X] S] [IsScalarTower k k[X] S] [Module.Finite k[X] S]

/-- A section of a finite polynomial chart is integral over any ring
containing the constants and the chosen parameter. -/
lemma integral_over_parameter (l : S →ₐ[k] F)
    {D : Type*} [CommRing D] [Algebra D F] (c : k →+* D)
    (hc : ∀ a, algebraMap D F (c a) = algebraMap k F a)
    (t : D) (ht : algebraMap D F t = l (algebraMap k[X] S X)) (x : S) :
    IsIntegral D (l x) := by
  refine (Algebra.IsIntegral.isIntegral (R := k[X]) x).map_of_comp_eq
    (eval₂RingHom c t) (l : S →+* F) ?_
  apply Polynomial.ringHom_ext
  · intro a
    change algebraMap D F (eval₂ c t (C a)) = l (algebraMap k[X] S (algebraMap k k[X] a))
    rw [eval₂_C, hc, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  · change algebraMap D F (eval₂ c t X) = _
    rw [eval₂_X]
    exact ht

/-- Multiplication by a high enough power of the reciprocal parameter brings
a section into the normal opposite chart. -/
lemma clear_parameter (l : S →ₐ[k] F)
    {T : Type*} [CommRing T] [Algebra k T] [Algebra T F] [IsScalarTower k T F]
    [IsDomain T] [IsIntegrallyClosed T] [IsFractionRing T F]
    (u : T) (hu : l (algebraMap k[X] S X) * algebraMap T F u = 1) (x : S) :
    ∃ (n : ℕ) (y : T), l x = l (algebraMap k[X] S X) ^ n * algebraMap T F y := by
  let D := Localization.Away u
  let φ := algebraMap T F
  have hn : IsUnit (φ u) := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hu)
  let g : D →+* F := IsLocalization.Away.lift u hn
  let : Algebra D F := g.toAlgebra
  have hg (z : T) : algebraMap D F (algebraMap T D z) = φ z :=
    IsLocalization.Away.lift_eq u hn z
  have : IsScalarTower T D F := IsScalarTower.of_algebraMap_eq fun z ↦ (hg z).symm
  have hunit : IsUnit (algebraMap T D u) := IsLocalization.Away.algebraMap_isUnit u
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv'.mp hunit
  have ht' : algebraMap D F t = l (algebraMap k[X] S X) := by
    apply mul_right_cancel₀ hn.ne_zero
    rw [show φ u = _ from (hg u).symm, ← map_mul, ht, map_one, hg]
    exact hu.symm
  have hi := integral_over_parameter l ((algebraMap T D).comp (algebraMap k T))
    (fun a ↦ by rw [RingHom.comp_apply, hg]; exact (IsScalarTower.algebraMap_apply k T F a).symm)
    t ht' x
  obtain ⟨⟨z, ⟨n, rfl⟩⟩, hz⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers u) _ hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  refine ⟨n, y, ?_⟩
  change algebraMap T F y = (u ^ n) • l x at hy
  rw [hy, Algebra.smul_def, map_pow, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]

end Algebra.CurveCovers
