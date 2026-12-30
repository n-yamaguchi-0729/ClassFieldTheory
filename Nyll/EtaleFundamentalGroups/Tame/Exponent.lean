/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Tame.PrimeToTameProjection
import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Quotients of exponent prime to the characteristic are tame -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

namespace EtaleFundamentalGroups.Tame

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j] (x : Spec (.of Ω) ⟶ U)

/-- A common exponent suffices, without any bound on the degree or
any restriction on the commutator subgroup. -/
theorem tameProjection_ker_le_of_exponent (N : OpenNormalSubgroup π₁ᵉᵗ(x))
    {n : ℕ} (hn : (n : k) ≠ 0) (he : ∀ γ : π₁ᵉᵗ(x), γ ^ n ∈ N) :
    (tameProjection c j x).toMonoidHom.ker ≤ N.toSubgroup := by
  let p := ringChar k
  let Q := π₁ᵉᵗ(x) ⧸ N.toSubgroup
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  have hq : FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ) Q := by
    refine ⟨inferInstance, ?_⟩
    intro q _ hq hd
    have hqp : q = p := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hq
    subst q
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨γ, rfl⟩ := quotientProj_surjective N a
    apply hn
    apply (CharP.cast_eq_zero_iff k p n).mpr
    rw [← ha]
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    exact quotientProj_eq_one_iff.mpr (he γ)
  have hb := HasOpenNormalBasisInClass.of_finite_discrete
    (FiniteGroupClass.sigmaGroup_quotientClosed _) hq
  intro γ hγ
  exact quotientProj_eq_one_iff.mp
    (tameProjection_ker_le_proSigma c j p (not_not.mpr rfl) hb x (quotientProj N) hγ)

end EtaleFundamentalGroups.Tame
