/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacteristicPrimary
public import Nyll.ProCGroups.Abelian.PrimaryDiscrete

/-! # Primary components of the kernel of the tame degree -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

local notation "A" => TameClasses p
local notation "d" => tameDegree p
local notation "ρ" => tameReciprocity p z

theorem torsion_tame_quotient {t : A} (ht : d t ≠ 0) :
    IsAddTorsion (A ⧸ AddSubgroup.zmultiples t) := by
  let H := AddSubgroup.zmultiples t
  let f := (QuotientAddGroup.mk' H).comp (tameQuotient p)
  obtain ⟨a, rfl⟩ := surjective_tameQuotient p t
  have ha : f a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
  have : DiscreteTopology (A ⧸ H) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  have hf : Continuous f := QuotientAddGroup.continuous_mk.comp (continuous_tameQuotient p)
  intro b
  obtain ⟨c, rfl⟩ := ((QuotientAddGroup.mk'_surjective H).comp (surjective_tameQuotient p)) b
  exact torsion_of_nonzero_degree p f hf ha ht c

theorem torsion_tame_degree_ker : IsAddTorsion (d).ker := by
  intro x
  obtain ⟨a, ha⟩ := surjective_tameQuotient p x.val
  have h : degree p a = 0 := by rw [← tameDegree_mk, ha]; exact x.property
  obtain ⟨m, hm, he⟩ :=
    (torsion_of_degree_zero p _ (continuous_tameQuotient p) a h).exists_nsmul_eq_zero
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext (by
    change m • x.val = 0
    rw [← ha, he])⟩

/-- One discrete quotient detects all primary elements at once, even if
the target of a character is infinite. -/
theorem finite_tame_primary_of_extensions {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ∀ H : AddSubgroup A, (∀ x : A ⧸ H, ∃ n : ℕ, ℓ ^ n • x = 0) →
      ∃ ψ : Additive (TameAbelian p z) →+ (A ⧸ H),
        Continuous ψ ∧ ψ.comp ρ = QuotientAddGroup.mk' H) :
    Finite (AddCommGroup.primaryComponent (d).ker ℓ) ∧
      Function.Injective (((ρ).comp (d).ker.subtype).comp
        (AddCommGroup.primaryComponent (d).ker ℓ).subtype) := by
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  have ht : d (tameQuotient p (cycles p a)) ≠ 0 := by
    rw [tameDegree_mk, degree_cycles]
    exact ha.ne'
  obtain ⟨H, hp, hi⟩ := exists_primary_detector d ht (torsion_tame_quotient p ht) hℓ
  obtain ⟨ψ, hc, he⟩ := h H hp
  have hf : Finite (A ⧸ H) := by
    have : DiscreteTopology (A ⧸ H) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
    have hs : Function.Surjective ψ := by
      intro b
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective H b
      exact ⟨ρ c, DFunLike.congr_fun he c⟩
    have hfin := (isCompact_range hc).finite_of_discrete
    rw [Set.range_eq_univ.mpr hs] at hfin
    exact Set.finite_univ_iff.mp hfin
  refine ⟨Finite.of_injective _ hi, ?_⟩
  intro x y hxy
  apply hi
  rw [← he]
  exact congrArg ψ hxy

/-- The characteristic-primary part of the degree-zero tame class
group is finite and injects under reciprocity in all dimensions. -/
theorem finite_tame_characteristic_primary :
    Finite (AddCommGroup.primaryComponent (d).ker (ringChar k)) ∧
      Function.Injective (((ρ).comp (d).ker.subtype).comp
        (AddCommGroup.primaryComponent (d).ker (ringChar k)).subtype) := by
  have hℓ := CharP.prime_ringChar k
  apply finite_tame_primary_of_extensions p z hℓ
  intro H hp
  have : DiscreteTopology (A ⧸ H) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  have ht : IsAddTorsion (A ⧸ H) := by
    intro x
    obtain ⟨n, hn⟩ := hp x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, pow_pos hℓ.pos n, hn⟩
  exact (tame_characteristic_extension p z (QuotientAddGroup.mk' H) ht
    (fun a => hp (QuotientAddGroup.mk' H a))).exists

end HigherDimensionalClassFieldTheory.Wiesend
