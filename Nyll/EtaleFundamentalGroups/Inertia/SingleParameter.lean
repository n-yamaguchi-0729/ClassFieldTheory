/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.SingleInertia
public import Nyll.EtaleFundamentalGroups.Inertia.StalkRadical

/-! # Killing each inertia image by a root upstairs -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

open Polynomial

/-- The roots of a prime-to-characteristic power of a nonzero element
of a separably closed field already belong to that field. -/
theorem mem_range_of_separable_radical {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω]
    (e : Ω →+* Λ) {t : Ω} (ht : t ≠ 0) {n : ℕ} (hn : IsUnit (n : Ω)) {b : Λ}
    (hb : b ^ n = e t) : ∃ a : Ω, e a = b := by
  let : Algebra Ω Λ := e.toAlgebra
  have he : aeval b (Polynomial.X ^ n - Polynomial.C t : Polynomial Ω) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hb
  have hs : IsSeparable Ω b :=
    (separable_X_pow_sub_C t hn.ne_zero ht).of_dvd (minpoly.dvd Ω b he)
  exact minpoly.mem_range_of_degree_eq_one Ω b
    (IsSepClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hs.isIntegral) hs)

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {F L : Type u} [Field F] [Field L]
    (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p]
    (q : Spec (.of L) ⟶ Y) [IsDominant q] [IsPreimmersion q]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [Algebra F Ω] [Algebra L Λ]
    [IsSepClosure F Ω] [IsSepClosure L Λ]

/-- A parameter root on the source kills the restricted image of an inertia
element when the inertia orders downstairs divide its invertible exponent.
The generic field extension is allowed to be inseparable. -/
theorem IsInertiaAt.trivial_of_parameter_root [IsSepClosed Ω] [Algebra F L]
    (f : Y ⟶ X) (hf : q ≫ f = Spec.algebraMap F L ≫ p)
    (e : Ω →+* Λ) (he : ∀ a, e (algebraMap F Ω a) = algebraMap L Λ (algebraMap F L a))
    (y : Y) [IsDiscreteValuationRing (X.presheaf.stalk (f y))]
    (σ : Gal(Λ/L)) (τ : Gal(Ω/F)) (h : ∀ a, e (τ a) = σ (e a))
    (hσ : IsInertiaAt q y σ)
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D] (χ : Gal(Ω/F) →ₜ* D)
    {n : ℕ} (hn : IsUnit (n : X.presheaf.stalk (f y)))
    (hχ : ∀ g, IsInertiaAt p (f y) g → χ g ^ n = 1)
    (hr : HasParameterRoot f y n) : χ τ = 1 := by
  let A := X.presheaf.stalk (f y)
  let B := Y.presheaf.stalk y
  let : Algebra A F := genericFieldSourceStalkAlgebra p (f y)
  let : Algebra B L := genericFieldSourceStalkAlgebra q y
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing p (f y)
  obtain ⟨t, ht, a, ha⟩ := hr
  let u := algebraMap F Ω (algebraMap A F t)
  let b := algebraMap L Λ (algebraMap B L a)
  have hb : b ^ n = e u := by
    unfold b u
    rw [← map_pow, ← map_pow, ha, he]
    exact congrArg (algebraMap L Λ)
      (RingHom.congr_fun (genericFieldSourceStalkMap_comp p q f hf y) t)
  have hu : u ≠ 0 := by
    intro heq
    apply ht.ne_zero
    apply IsFractionRing.injective A F
    apply (algebraMap F Ω).injective
    simpa only [map_zero] using heq
  have hn' : IsUnit (n : Ω) := by
    simpa only [map_natCast] using (hn.map (algebraMap A F)).map (algebraMap F Ω)
  obtain ⟨v, hv⟩ := mem_range_of_separable_radical e hu hn' hb
  refine IsInertiaAt.trivial_of_fixed_root p (f y) χ hn hχ τ
    (isInertiaAt_of_square p q f hf e he y σ τ h hσ) ht (a := v) (e.injective ?_) (e.injective ?_)
  · rw [map_pow, hv]
    exact hb
  · rw [h, hv]
    exact σ.commutes (algebraMap B L a)

end EtaleFundamentalGroups.Inertia
