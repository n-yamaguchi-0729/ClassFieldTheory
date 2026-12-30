/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.CurveTest
public import Nyll.ProCGroups.Abelian.DenseFibre

/-! # Bounding a Chow character from one fibre of a finite quotient -/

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

/-- A bound on the values over a single fibre of a finite quotient on a nonempty
open controls every value on the whole surface. Two tests of coprime degrees remove
the multiplicity of the field extension, even at points outside the open. -/
theorem nsmul_fieldPoint_eq_zero_of_fibre (c : G) (r : ℕ)
    (hb : ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → δ g = c → r • χ (ChowZero.fieldPoint p (x ≫ j)) = 0)
    {D : Type u} [Field D] [Finite D] (t : Spec (.of D) ⟶ X) :
    (Nat.card G * r) • χ (ChowZero.fieldPoint p t) = 0 := by
  let a := (Nat.card G * r) • χ (ChowZero.fieldPoint p t)
  suffices hn : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ n.Coprime m ∧ n • a = 0 by
    obtain ⟨m, hm, -, ha⟩ := hn 1 Nat.one_pos
    obtain ⟨n, -, hc, hb'⟩ := hn m hm
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
      (addOrderOf_dvd_of_nsmul_eq_zero hb') (addOrderOf_dvd_of_nsmul_eq_zero ha))
  intro m hm
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨H, grp, top, compact, f, ψ, n, hn, hc, hf, hF, hl, -⟩ :=
    exists_curve_test χ j δ hp hd hD hs (Set.finite_range t) m hm
  refine ⟨n, hn, hc.of_dvd_right (dvd_mul_left m _), ?_⟩
  obtain ⟨b, hbc⟩ := hf c
  obtain ⟨d, he⟩ := hl t Set.Subset.rfl
  have hψ : ψ d ^ (Nat.card G * r) = 1 := by
    apply pow_card_mul_eq_one_of_dense_fibre hF f ψ b
    rintro v ⟨E, fld, fin, x, g, hg, hv, hv'⟩ hfb
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, ← hv']
    exact hb hg (hv.trans (hfb.trans hbc))
  unfold a
  rw [smul_comm, ← he, ← toAdd_pow, hψ]
  rfl

/-- The bound on field-valued points gives a bound on the entire Chow group. -/
theorem nsmul_eq_zero_of_fibre (c : G) (r : ℕ)
    (hb : ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → δ g = c → r • χ (ChowZero.fieldPoint p (x ≫ j)) = 0)
    (a : ChowZero p) : (Nat.card G * r) • χ a = 0 := by
  have he : (Nat.card G * r) • χ = 0 := by
    apply ChowZero.hom_ext_fieldPoint p
    intro E _ _ x
    exact nsmul_fieldPoint_eq_zero_of_fibre χ j δ hp hd hD hs c r hb x
  exact DFunLike.congr_fun he a

end HigherDimensionalClassFieldTheory.Surfaces
