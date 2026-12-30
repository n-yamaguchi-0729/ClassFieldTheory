/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBound

/-! # Trace bounds on repeated components

After base change along a curve the generic fibre of a Galois cover can be
disconnected. A product of copies of the same algebra, split locally into
fields, still gives the bound for a single field factor at the place tested. -/

public section

open IsLocalRing
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {A D B : Type*} [CommRing A] [CommRing D] [CommRing B]
    [Algebra D B] [Module.Free D B] [Module.Finite D B]
    [Algebra A D] [Algebra A B] [IsScalarTower A D B]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianRing R (maximalIdeal R)]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra A R] [Algebra A K] [IsScalarTower A R K]
    [Algebra D K] [IsScalarTower A D K]
    {ι : Type*} [Finite ι] {T : Type*} [CommRing T] [Algebra K T]
    {J : Type*} [Finite J] (L : J → Type*) [∀ j, Field (L j)]
    [∀ j, Algebra K (L j)] [∀ j, FiniteDimensional K (L j)]
    [∀ j, Algebra.IsSeparable K (L j)] [∀ j, Algebra R (L j)]
    [∀ j, IsScalarTower R K (L j)]

/-- A bound for the total trace guarantees the same depth on one of the
local factors of the common algebra, independently of the number of copies. -/
theorem exists_factor_norm_of_integral_trace_pow_pi
    (e : K ⊗[D] B ≃ₐ[K] (ι → T)) (e₀ : T ≃ₐ[K] ∀ j, L j)
    (f : A) {N : ℕ} (b : B) (hb : IsIntegral A b)
    (ht : Algebra.trace D B b = algebraMap A D (f ^ N))
    {n : ℕ} (hn : algebraMap A R f ∉ maximalIdeal R ^ (n + 1)) :
    ∃ j, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (2 * (n * N) + 1) →
      ∃ v : (L j)ˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  let e₁ : (ι → ∀ j, L j) ≃ₐ[K] ∀ i : ι × J, L i.2 :=
    { toFun := fun x i => x i.1 i.2
      invFun := fun x i j => x (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨i, h⟩ := exists_factor_norm_of_integral_trace_pow R K (fun i : ι × J => L i.2)
    ((e.trans (AlgEquiv.piCongrRight fun _ => e₀)).trans e₁) f b hb ht hn
  exact ⟨i.2, h⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
