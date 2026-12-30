/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.PointDerivation
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Lifting the infinitesimal motion of the parameters

A linear map which is already linear over the special fibre on its defining
ideal descends modulo the square of that ideal. A section of the first
infinitesimal neighbourhood then turns the map into a relative derivation.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k A C S : Type*} [Field k] [CommRing A] [CommRing C] [CommRing S]
  [Algebra k A] [Algebra k C] [Algebra k S] [Algebra A C] [Algebra A S]
  [IsScalarTower k A C] [IsScalarTower k A S]

/-- Prescribe a tangent on the ideal of a formally smooth special fibre. -/
theorem tangent_lift [FormallySmooth A S] (ρ : C →ₐ[A] S) (hs : Function.Surjective ρ)
    (μ : C →ₗ[k] S) (hm : ∀ x, ρ x = 0 → ∀ y, μ (x * y) = μ x * ρ y) :
    ∃ d : C →ₗ[k] S, PointLeibniz (ρ.restrictScalars k) d ∧
      (∀ a : A, d (algebraMap A C a) = 0) ∧ (∀ c, ρ c = 0 → d c = μ c) := by
  let I := RingHom.ker (ρ : C →+* S)
  let q := Ideal.Quotient.mkₐ A (I * I)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have h : ∀ x, x ∈ I * I → ρ x = 0 := fun _ hx ↦ Ideal.mul_le_left hx
  let π := Ideal.Quotient.liftₐ (I * I) ρ h
  have hp (x : C) : π (q x) = ρ x := rfl
  have hπ : Function.Surjective π := by
    intro s
    obtain ⟨x, rfl⟩ := hs s
    exact ⟨q x, rfl⟩
  have hsq (x y : C ⧸ (I * I)) (hx : π x = 0) (hy : π y = 0) : x * y = 0 := by
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_mul (show a ∈ I from hx) (show b ∈ I from hy))
  have hnil : IsNilpotent (RingHom.ker (π : C ⧸ (I * I) →+* S)) := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact eq_bot_iff.mpr (Ideal.mul_le.mpr fun a ha b hb ↦ hsq a b ha hb)
  let σ := FormallySmooth.liftOfSurjective (AlgHom.id A S) π hπ hnil
  have hσ (s : S) : π (σ s) = s := FormallySmooth.liftOfSurjective_apply _ _ _ _ s
  let δ := (q.toLinearMap - (σ.comp ρ).toLinearMap).restrictScalars k
  have hδ (x : C) : δ x = q x - σ (ρ x) := rfl
  have hz (x : C) : π (δ x) = 0 := by rw [hδ, map_sub, hp, hσ, sub_self]
  let f := (q.restrictScalars k).toLinearMap
  have hf : Function.Surjective f := hq
  have hker : LinearMap.ker f ≤ LinearMap.ker μ := by
    intro c hc
    have hc' : c ∈ I • I := Ideal.Quotient.eq_zero_iff_mem.mp hc
    change μ c = 0
    refine Submodule.smul_induction_on hc' ?_ ?_
    · intro x hx y hy
      change μ (x * y) = 0
      rw [hm x hx, show ρ y = 0 from hy, mul_zero]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  let ν := (f.liftOfSurjective hf) ⟨μ, hker⟩
  have hν (x : C) : ν (q x) = μ x := LinearMap.equivOfSurjective_apply hf hker
  have hνδ (x y : C) : ν (δ x * q y) = ρ y * ν (δ x) := by
    obtain ⟨a, ha⟩ := hq (δ x)
    have ha' : ρ a = 0 := by rw [← hp, ha, hz]
    rw [← ha, ← map_mul, hν, hν, hm a ha', mul_comm]
  refine ⟨ν.comp δ, ?_, ?_, ?_⟩
  · intro x y
    have eq : δ (x * y) = δ y * q x + δ x * q y := by
      have e := hsq _ _ (hz x) (hz y)
      simp only [hδ, map_mul] at e ⊢
      linear_combination -e
    simp only [LinearMap.comp_apply, eq, map_add, hνδ, AlgHom.restrictScalars_apply]
  · intro a
    rw [LinearMap.comp_apply, hδ, ρ.commutes, σ.commutes, q.commutes, sub_self, map_zero]
  · intro c hc
    rw [LinearMap.comp_apply, hδ, hc, map_zero, sub_zero, hν]

end Algebra.CurveCovers
