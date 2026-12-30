/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Exponent

/-! # Interpolating a Chow character on an open of a surface -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X U : Scheme.{u}} [IsIntegral U] {p : X ⟶ Spec (.of k)} [IsProper p]
    (χ : ChowZero p →+ T) (j : U ⟶ X) {z : Spec (.of Ω) ⟶ U}
    {G : Type v} [Group G] [TopologicalSpace G] (δ : π₁ᵉᵗ(z) →ₜ* G)

variable [Smooth p] [GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [IsOpenImmersion j] [Finite G] [DiscreteTopology G]
    (hD : Dense (fieldFrobeniusElements z)) (hs : Function.Surjective δ)

include hp hd hD hs

/-- Construct an interpolating character on any given finite set of points. -/
private theorem exists_interpolation_on_finite
    (hker : ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → δ g = 1 → χ (ChowZero.fieldPoint p (x ≫ j)) = 0)
    {S : Set X} (hS : S.Finite) :
    ∃ φ : G →* M, ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → Set.range (x ≫ j) ⊆ S →
        (φ (δ g)).toAdd = χ (ChowZero.fieldPoint p (x ≫ j)) := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨H, grp, top, compact, f, ψ, n, -, hc, hf, hF, -, hl⟩ :=
    exists_curve_test χ j δ hp hd hD hs hS 1 Nat.one_pos
  rw [mul_one] at hc
  obtain ⟨φ, hφ, -⟩ := existsUnique_factor_of_dense_fibre hF f ψ hf 1 (by
    rintro a ⟨E, _, _, x, g, hg, ha, he⟩ hfa
    apply Multiplicative.toAdd.injective
    rw [← he]
    exact hker hg (ha.trans (hfa.trans (map_one f))))
  refine ⟨φ.toMonoidHom, ?_⟩
  intro E _ _ x g hg hx
  obtain ⟨b, hb, hχ⟩ := hl hg hx
  let a := χ (ChowZero.fieldPoint p (x ≫ j))
  change (φ (δ g)).toAdd = a
  have hpow : n • (φ (δ g)).toAdd = n • a := by
    have e : φ (δ g ^ n) = φ (f b) := isConj_iff_eq.mp (φ.toMonoidHom.map_isConj hb)
    rw [← toAdd_pow, ← map_pow, e]
    exact (congrArg Multiplicative.toAdd (DFunLike.congr_fun hφ b)).trans hχ
  have hcard : Nat.card G • a = 0 := by
    have h := nsmul_fieldPoint_eq_zero_of_fibre χ j δ hp hd hD hs 1 1 (by
      intro D _ _ t b hb he
      rw [one_smul]
      exact hker hb he) (x ≫ j)
    rwa [mul_one] at h
  apply sub_eq_zero.mp
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  refine Nat.eq_one_of_dvd_coprimes hc (addOrderOf_dvd_of_nsmul_eq_zero ?_)
    (addOrderOf_dvd_of_nsmul_eq_zero ?_)
  · rw [nsmul_sub, hpow, sub_self]
  · rw [nsmul_sub, hcard, ← toAdd_pow, ← map_pow, pow_card_eq_one', map_one,
      toAdd_one, sub_zero]

/-- If a Chow character vanishes at every point with trivial Frobenius in a finite
quotient, a single character of the quotient interpolates it on the whole open.
We add representatives of the quotient to each test, forcing uniqueness. -/
theorem exists_interpolation_on_quotient
    (hker : ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → δ g = 1 → χ (ChowZero.fieldPoint p (x ≫ j)) = 0) :
    ∃ φ : G →* M, ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → (φ (δ g)).toAdd = χ (ChowZero.fieldPoint p (x ≫ j)) := by
  obtain ⟨A, hA, hA'⟩ := exists_finite_frobenius_representatives δ hD hs
  obtain ⟨φ, hφ⟩ := exists_interpolation_on_finite χ j δ hp hd hD hs hker (hA.image j)
  refine ⟨φ, ?_⟩
  intro E _ _ x g hg
  obtain ⟨ψ, hψ⟩ := exists_interpolation_on_finite χ j δ hp hd hD hs hker
    ((hA.image j).union (Set.finite_range (x ≫ j)))
  obtain ⟨D, fld, fin, y, b, hy, hb, he⟩ := hA' (δ g)
  have ht : Set.range (y ≫ j) ⊆ j '' A := by
    rintro _ ⟨v, rfl⟩
    exact ⟨y v, hy (Set.mem_range_self _), rfl⟩
  have h := (hφ hb ht).trans (hψ hb (ht.trans Set.subset_union_left)).symm
  rw [he] at h
  exact h.trans (hψ hg Set.subset_union_right)

end HigherDimensionalClassFieldTheory.Surfaces
