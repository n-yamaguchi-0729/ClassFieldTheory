/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryRule

/-! # Passing between pointwise and uniform primary bounds -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

namespace SplittingRule

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

variable {D : SplittingRule X}

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {ℓ n r : ℕ}

/-- Every point order is a power of ℓ. There is no common exponent in this definition. -/
def IsPrimary (D : SplittingRule X) (ℓ : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), ∃ m : ℕ, D.After (ℓ ^ m) x

theorem IsPrimary.pull (h : D.IsPrimary ℓ) (i : Y ⟶ X) : (D.pull i).IsPrimary ℓ := by
  intro F _ _ x
  obtain ⟨n, hn⟩ := h (x ≫ i)
  exact ⟨n, (after_pull _ _ _ _).mpr hn⟩

theorem HasPoints.isPrimary (h : D.HasPoints) (hℓ : ℓ.Prime) :
    (D.primary ℓ).IsPrimary ℓ := by
  intro F _ _ x
  have := cyclic_point_quotient (h.atPoint x)
  obtain ⟨m, hm⟩ := primaryKernel_exponent (h.atPoint x) inferInstance hℓ
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ F) (𝟙 _)
  refine ⟨m, ?_⟩
  have he := Fits.after_iff (Fits.primary (h.fits x) inferInstance hℓ) (𝟙 _) hg (ℓ ^ m)
  rw [← primary_pull, after_pull, Category.id_comp] at he
  exact he.mpr (hm g)

theorem HasPoints.after_dvd (h : D.HasPoints) (x : Spec (.of E) ⟶ X)
    (hn : D.After n x) (hr : n ∣ r) : D.After r x := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  obtain ⟨m, rfl⟩ := hr
  rw [h.after_iff x hg, pow_mul]
  exact (h.atPoint x).toSubgroup.pow_mem ((h.after_iff x hg n).mp hn) m

theorem HasPoints.after_of_coprime (h : D.HasPoints) (x : Spec (.of E) ⟶ X)
    (hr : D.After r x) {m : ℕ} (hc : m.Coprime r) :
    D.After (n * m) x ↔ D.After n x := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  rw [h.after_iff x hg, h.after_iff x hg, pow_mul]
  apply pow_mem_iff_of_coprime (h.atPoint x).toSubgroup _ hc
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact (h.atPoint x).toSubgroup.pow_mem ((h.after_iff x hg r).mp hr) n

theorem HasPoints.after_extension (h : D.HasPoints) (x : Spec (.of E) ⟶ X)
    (F : Type u) [Field F] [Finite F] [Algebra E F] (n : ℕ) :
    D.After n (Spec.algebraMap E F ≫ x) ↔ D.After (n * Module.finrank E F) x := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  have he := Fits.after_iff (h.fits x) _ (hg.extension F) n
  rw [after_pull, Category.comp_id] at he
  rw [he, h.after_iff x hg, Nat.mul_comm, pow_mul]

theorem HasPoints.one_iff (h : D.HasPoints) (x : Spec (.of E) ⟶ X) :
    D.After 1 x ↔ D.splits x := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  rw [h.after_iff x hg, pow_one, h.splits_iff x hg]

/-- A common exponent on a primary rule may always be replaced by
a power of the distinguished prime. -/
theorem IsPrimary.bound (hp : D.IsPrimary ℓ) (h : D.HasPoints) (hℓ : ℓ.Prime)
    (hn : n ≠ 0) (hb : D.Exponent n) : ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  obtain ⟨e, k, hk, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.ne_one
  refine ⟨e, ?_⟩
  intro F _ _ x
  obtain ⟨r, hr⟩ := hp x
  have hc := (hℓ.coprime_iff_not_dvd.mpr hk).symm.pow_right r
  exact (h.after_of_coprime x hr hc).mp (he ▸ hb x)

/-- An effective primary rule has bounded exponent by compactness. -/
theorem Fits.primary_exponent [IsIntegral X] {z : Spec (.of Ω) ⟶ X}
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : D.Fits N) (hd : Dense (fieldFrobeniusElements z))
    (hp : D.IsPrimary ℓ) (hℓ : ℓ.Prime) :
    ∃ m : ℕ, ∀ g : π₁ᵉᵗ(z), g ^ (ℓ ^ m) ∈ N := by
  have hn : D.Exponent (Nat.card (π₁ᵉᵗ(z) ⧸ N.toSubgroup)) :=
    (h.exponent_iff hd _).mpr (pow_card_mem_openNormal N)
  obtain ⟨m, hm⟩ := hp.bound h.hasPoints hℓ (n := Nat.card (π₁ᵉᵗ(z) ⧸ N.toSubgroup))
    Nat.card_pos.ne' hn
  exact ⟨m, (h.exponent_iff hd _).mp hm⟩

end SplittingRule

end AlgebraicGeometry.FiniteEtale
