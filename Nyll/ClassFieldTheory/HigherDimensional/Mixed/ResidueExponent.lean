/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RegularExponent
public import Nyll.ProCGroups.Abelian.PrimaryExponent
import Nyll.EtaleFundamentalGroups.Frobenius.Cyclotomic

/-! # Bounding the primary part of the orders of arithmetic residue units -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    {ℓ : ℕ} (huℓ : IsUnit (ℓ : Γ(X, ⊤)))

include p hX huℓ in
/-- The ℓ-parts of the orders of residue units are bounded on a
nonempty open inside any prescribed nonempty open of Frobenius classes. -/
theorem exists_open_residue_bound (hℓ : ℓ.Prime)
    (U : Set π₁ᵉᵗ(z)) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ (m : ℕ) (V : Set π₁ᵉᵗ(z)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
        IsFieldFrobenius z x g → g ∈ V → ¬ℓ ^ m ∣ Nat.card E - 1 := by
  have := isNormal_of_isRegular X hX
  obtain ⟨a, ⟨F, _, _, y, hy⟩, ha⟩ := (dense_fieldFrobeniusElements p z).exists_mem_open ho hu
  let m := Nat.card F
  have hl : Nat.card F < ℓ ^ m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hℓ.two_le m)
  let := Fintype.ofFinite F
  have hp : 0 < Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hn : IsUnit ((ℓ ^ m : ℕ) : Γ(X, ⊤)) := by rw [Nat.cast_pow]; exact huℓ.pow _
  let f := X.toSpecΓ
  obtain ⟨V, hv, he⟩ := exists_open_cyclotomic (z ≫ f) (ℓ ^ m) hn
  refine ⟨m, U ∩ (fundamentalGroupHom f z) ⁻¹' V,
    ho.inter (hv.preimage (fundamentalGroupHom f z).continuous), ⟨a, ha, ?_⟩,
    Set.inter_subset_left, ?_⟩
  · exact (he _ _ (hy.map f)).mpr (fun hd ↦ hl.not_ge
      ((Nat.le_of_dvd hp hd).trans (Nat.sub_le _ _)))
  · intro E _ _ x g hg hv'
    exact (he _ _ (hg.map f)).mp hv'.2

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (θ : Classes p →+ T) (hc : Continuous θ)
    {d : ℕ} (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)

include hX huℓ hc hp in
/-- A bound up to the order of the field units on any nonempty open of
Frobenius elements implies one primary bound on the entire class group. -/
theorem exists_exponent_of_residue_multiple (hℓ : ℓ.Prime)
    (U : Set π₁ᵉᵗ(z)) (ho : IsOpen U) (hu : U.Nonempty)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → g ∈ U → ℓ ^ d • (Nat.card E - 1) • θ (fieldClass p x) = 0) :
    ∃ a : ℕ, ∀ x, ℓ ^ a • θ x = 0 := by
  obtain ⟨m, V, hv, ⟨g, hg⟩, hVU, hm⟩ := exists_open_residue_bound p hX z huℓ hℓ U ho hu
  have hv' : IsOpen ((fun b => b * g) ⁻¹' V) := hv.preimage (continuous_id.mul continuous_const)
  have h1 : 1 ∈ (fun b => b * g) ⁻¹' V := show 1 * g ∈ V from (one_mul g).symm ▸ hg
  obtain ⟨N, hn⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one hv' h1
  let c := Nat.card (π₁ᵉᵗ(z) ⧸ (N : Subgroup π₁ᵉᵗ(z)))
  have hc' : 0 < c := Nat.card_pos
  have hl : c < ℓ ^ c := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hℓ.two_le c)
  have h (x) : (c * ℓ ^ (d + m)) • θ x = 0 := by
    refine nsmul_eq_zero_of_regular_frobenius_fibre p hX θ hc (quotientProj N)
      (quotientProj_surjective N) (quotientProj N g) _ ?_ x
    intro E _ _ t γ hγ he
    have hmem : γ / g * g ∈ V := hn (quotientProj_eq_quotientProj_iff.mp he)
    rw [div_mul_cancel] at hmem
    exact primary_nsmul_of_not_dvd hℓ (hp _) (hm t γ hγ hmem) (hb t γ hγ (hVU hmem))
  refine ⟨d + m + c, fun x => primary_nsmul_of_not_dvd hℓ (hp x)
    (fun hdiv => hl.not_ge (Nat.le_of_dvd hc' hdiv)) ?_⟩
  rw [← mul_smul, Nat.mul_comm]
  exact h x

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
