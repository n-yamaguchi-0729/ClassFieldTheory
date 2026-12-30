/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryKernel
public import Nyll.EtaleFundamentalGroups.CoveringData.Exponent
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Primary splitting rules and uniform exponents -/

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

variable (D) (ℓ n : ℕ)

/-- Complete splitting after extension of degree n. The zero case is vacuous
and corresponds to the zeroth power. -/
def After (n : ℕ) (x : Spec (.of E) ⟶ X) : Prop :=
  ∀ (F : Type u) [Field F] [Finite F] [Algebra E F], Module.finrank E F = n →
    D.splits (Spec.algebraMap E F ≫ x)

/-- A common multiple of all the orders measured at finite-field points. -/
def Exponent (n : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), D.After n x

/-- The ℓ-primary rule detects splitting after an extension of degree prime to ℓ. -/
def primary (ℓ : ℕ) : SplittingRule X where
  splits x := ∃ n : ℕ, ¬ ℓ ∣ n ∧ D.After n x

omit [Finite E] in
theorem after_pull (i : Y ⟶ X) (x : Spec (.of E) ⟶ Y) :
    (D.pull i).After n x ↔ D.After n (x ≫ i) := by
  simp only [After, pull_splits, Category.assoc]

@[simp]
theorem primary_pull (i : Y ⟶ X) : (D.primary ℓ).pull i = (D.pull i).primary ℓ := by
  simp only [pull, primary, After, Category.assoc]

variable {D ℓ n}

theorem Exponent.pull (h : D.Exponent n) (i : Y ⟶ X) : (D.pull i).Exponent n :=
  fun x => (D.after_pull n i x).mpr (h (x ≫ i))

section Effective

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X} {N : OpenNormalSubgroup π₁ᵉᵗ(z)}

theorem Fits.after_iff (h : D.Fits N) (x : Spec (.of E) ⟶ X) {g : π₁ᵉᵗ(z)}
    (hg : IsFieldFrobenius z x g) (n : ℕ) : D.After n x ↔ g ^ n ∈ N := by
  constructor
  · intro ha
    by_cases hn : n = 0
    · rw [hn, pow_zero]; exact N.toSubgroup.one_mem
    let := Fintype.ofFinite E
    have : NeZero n := ⟨hn⟩
    have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
    let F := ULift.{u} (FiniteField.Extension E (ringChar E) n)
    have hf : Module.finrank E F = n := by
      unfold F
      rw [finrank_ulift, FiniteField.finrank_extension]
    exact hf ▸ (h _ (hg.extension F)).mpr (ha F hf)
  · intro ht F _ _ _ he
    exact (h _ (hg.extension F)).mp (he.symm ▸ ht)

theorem Fits.exponent_iff (h : D.Fits N) (hd : Dense (fieldFrobeniusElements z)) (n : ℕ) :
    D.Exponent n ↔ ∀ g : π₁ᵉᵗ(z), g ^ n ∈ N := by
  constructor
  · intro hn
    apply pow_mem_of_frobenius hd
    rintro g ⟨E, _, _, x, hg⟩
    exact (h.after_iff x hg n).mp (hn x)
  · intro hn F _ _ x
    obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
    exact (h.after_iff x hg n).mpr (hn g)

theorem Fits.primary (h : D.Fits N) (ha : IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup))
    (hℓ : ℓ.Prime) : (D.primary ℓ).Fits (primaryKernel N ha hℓ) := by
  intro F _ _ x g hg
  exact (mem_primaryKernel N ha hℓ).trans (exists_congr fun m =>
    and_congr_right fun _ => (h.after_iff x hg m).symm)

end Effective

theorem HasPoints.after_iff (h : D.HasPoints) (x : Spec (.of E) ⟶ X)
    {g : π₁ᵉᵗ(ξ₀ E)} (hg : IsFieldFrobenius (ξ₀ E) (𝟙 _) g) (n : ℕ) :
    D.After n x ↔ g ^ n ∈ h.atPoint x := by
  simpa only [after_pull, Category.id_comp] using Fits.after_iff (h.fits x) (𝟙 _) hg n

theorem HasPoints.primary (h : D.HasPoints) (hℓ : ℓ.Prime) :
    (D.primary ℓ).HasPoints := by
  intro F _ _ x
  rw [primary_pull]
  have := cyclic_point_quotient (h.atPoint x)
  exact ⟨_, Fits.primary (h.fits x) inferInstance hℓ⟩

theorem HasPoints.splits_iff_all_primary (h : D.HasPoints) (x : Spec (.of E) ⟶ X) :
    D.splits x ↔ ∀ ℓ : ℕ, ℓ.Prime → (D.primary ℓ).splits x := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  have := cyclic_point_quotient (h.atPoint x)
  rw [h.splits_iff x hg, mem_iff_all_primary _ inferInstance]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  exact (mem_primaryKernel _ _ hq).trans (exists_congr fun n =>
    and_congr_right fun _ => (h.after_iff x hg n).symm)

end SplittingRule

end AlgebraicGeometry.FiniteEtale
