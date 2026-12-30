/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.AbelianKernels
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Primary parts of finite abelian quotients -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : OpenNormalSubgroup G) (ha : IsMulCommutative (G ⧸ N.toSubgroup))
    {ℓ : ℕ} (hℓ : ℓ.Prime)

/-- Kernel of the ℓ-part of the quotient. The power description makes
the operation commute with all inverse images, including nonsurjective maps. -/
def primaryKernel : OpenNormalSubgroup G := by
  let H : Subgroup G :=
    { carrier := {a | ∃ n : ℕ, ¬ ℓ ∣ n ∧ a ^ n ∈ N}
      one_mem' := ⟨1, hℓ.not_dvd_one, by rw [pow_one]; exact N.toSubgroup.one_mem⟩
      inv_mem' := by
        rintro a ⟨n, hn, h⟩
        exact ⟨n, hn, by rw [inv_pow]; exact N.toSubgroup.inv_mem h⟩
      mul_mem' := by
        rintro a b ⟨m, hm, hm'⟩ ⟨n, hn, hn'⟩
        refine ⟨m * n, fun h => (hℓ.dvd_mul.mp h).elim hm hn, ?_⟩
        apply quotientProj_eq_one_iff.mp
        have ha' : quotientProj N a ^ m = 1 := by
          rw [← map_pow]
          exact quotientProj_eq_one_iff.mpr hm'
        have hb' : quotientProj N b ^ n = 1 := by
          rw [← map_pow]
          exact quotientProj_eq_one_iff.mpr hn'
        have hc : Commute (quotientProj N a) (quotientProj N b) := mul_comm' _ _
        rw [map_pow, map_mul, hc.mul_pow, pow_mul, ha', one_pow, one_mul,
          Nat.mul_comm, pow_mul, hb', one_pow] }
  have hle : N.toSubgroup ≤ H := fun a h => ⟨1, hℓ.not_dvd_one, by rwa [pow_one]⟩
  refine { toOpenSubgroup := ⟨H, Subgroup.isOpen_mono hle N.toOpenSubgroup.isOpen⟩
           isNormal' := ?_ }
  constructor
  rintro a ⟨n, hn, h⟩ b
  exact ⟨n, hn, by rw [conj_pow]; exact N.isNormal'.conj_mem _ h _⟩

theorem mem_primaryKernel {a : G} :
    a ∈ primaryKernel N ha hℓ ↔ ∃ n : ℕ, ¬ ℓ ∣ n ∧ a ^ n ∈ N := Iff.rfl

theorem le_primaryKernel : N ≤ primaryKernel N ha hℓ :=
  fun _ h => ⟨1, hℓ.not_dvd_one, by rwa [pow_one]⟩

theorem primaryKernel_abelian :
    IsMulCommutative (G ⧸ (primaryKernel N ha hℓ).toSubgroup) :=
  abelian_quotient_mono (le_primaryKernel N ha hℓ) ha

theorem primaryKernel_exponent [CompactSpace G] :
    ∃ m : ℕ, ∀ a : G, a ^ (ℓ ^ m) ∈ primaryKernel N ha hℓ := by
  obtain ⟨m, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G ⧸ N.toSubgroup)).ne' ℓ hℓ.ne_one
  refine ⟨m, fun a => ⟨n, hn, ?_⟩⟩
  rw [← pow_mul, ← he]
  exact pow_card_mem_openNormal N a

theorem mem_iff_all_primary {a : G} :
    a ∈ N ↔ ∀ ℓ : ℕ, ∀ hℓ : ℓ.Prime, a ∈ primaryKernel N ha hℓ := by
  refine ⟨fun h _ hp => le_primaryKernel N ha hp h, fun h => ?_⟩
  apply quotientProj_eq_one_iff.mp
  apply orderOf_eq_one_iff.mp
  by_contra hne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨n, hn, hm⟩ := (mem_primaryKernel N ha hq).mp (h q hq)
  apply hn
  apply hd.trans
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  exact quotientProj_eq_one_iff.mpr hm

end AlgebraicGeometry.FiniteEtale
