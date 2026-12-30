/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.EtaleDescent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacterCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TamePrime
import Nyll.ProCGroups.Abelian.TorsionDetection

/-! # Combining the primary interpolations with finite prime support -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    {θ : Classes p →+ T}

omit [QuasiCompact p] in
/-- Compactness gives finiteness of the image for discrete coefficients. -/
theorem Interpolates.finite_range (hi : Interpolates p θ (𝟙 X)) (hc : Continuous θ) :
    Finite θ.range := by
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨ψ, ⟨hψ, he⟩, _⟩ := hi.extension hc z
  suffices h : (Set.range θ).Finite from h.to_subtype
  rw [← he]
  exact (isCompact_range hψ).finite_of_discrete.subset
    (Set.range_comp_subset_range (reciprocity p z) ψ)

omit [QuasiCompact p] [TopologicalSpace T] [DiscreteTopology T] in
/-- Finitely many discrete quotients suffice if their kernels intersect
trivially on the image of the character. -/
theorem etaleTrivial_of_finite_detection (θ : Classes p →+ T)
    {ι : Type*} [Finite ι] {B : ι → Type v} [∀ i, AddCommGroup (B i)]
    [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    (φ : ∀ i, Classes p →+ B i) (hi : ∀ i, Interpolates p (φ i) (𝟙 X))
    (hd : ∀ a, (∀ i, φ i a = 0) → θ a = 0) : EtaleTrivial p θ := by
  have h : Interpolates p (AddMonoidHom.pi φ) (𝟙 X) := by
    intro Ω _ _ z
    choose ψ hc he using fun i => hi i Ω z
    exact ⟨AddMonoidHom.pi ψ, continuous_pi hc, fun a => funext fun i => he i a⟩
  obtain ⟨Z, b, hZ, hb, hz⟩ := Interpolates.etaleTrivial p h
  exact ⟨Z, b, hZ, hb, fun a => hd _ fun i => congrFun (hz a) i⟩

omit [QuasiCompact p] in
private theorem eq_zero_of_no_prime_quotient {ℓ : ℕ} (hℓ : ℓ.Prime)
    (φ : Classes p →+ T) (hc : Continuous φ) (hi : Interpolates p φ (𝟙 X))
    (hp : IsAddPGroup ℓ T)
    (h : ∀ {B : Type v} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B],
      Nat.card B = ℓ → ∀ ψ : Classes p →+ B, Continuous ψ → φ.ker ≤ ψ.ker → ψ = 0) :
    φ = 0 := by
  have : Finite φ.range := hi.finite_range hc
  by_cases h0 : Subsingleton φ.range
  · exact AddMonoidHom.ext fun a => congrArg Subtype.val (Subsingleton.elim
      (φ.rangeRestrict a) (0 : φ.range))
  have : Nontrivial φ.range := not_subsingleton_iff_nontrivial.mp h0
  have hr : IsAddPGroup ℓ φ.range := by
    intro a
    obtain ⟨n, hn⟩ := hp a.val
    exact ⟨n, Subtype.ext hn⟩
  obtain ⟨H, hH⟩ := exists_prime_order_quotient hℓ hr
  have : DiscreteTopology (φ.range ⧸ H) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  let ψ := (QuotientAddGroup.mk' H).comp φ.rangeRestrict
  have hc' : Continuous φ.rangeRestrict := hc.subtype_mk _
  have he : ψ = 0 := h hH ψ (QuotientAddGroup.continuous_mk.comp hc') (by
    intro a ha
    have hx : φ.rangeRestrict a = 0 := Subtype.ext (AddMonoidHom.mem_ker.mp ha)
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hx, map_zero])
  have hs : Function.Surjective ψ :=
    (QuotientAddGroup.mk'_surjective H).comp φ.rangeRestrict_surjective
  have hz (a : φ.range ⧸ H) : a = 0 := by
    obtain ⟨x, rfl⟩ := hs a
    rw [he, AddMonoidHom.zero_apply]
  have : Subsingleton (φ.range ⧸ H) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact (hℓ.ne_one (hH.symm.trans (Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨0⟩⟩))).elim

/-- In the presence of primary tame interpolation it is enough to bound
the prime-order quotients of a single character. -/
theorem etaleTrivial_of_prime_support (ht : IsAddTorsion T) (θ : Classes p →+ T)
    (hc : Continuous θ) (hw : wildSubgroup p ≤ θ.ker) (N : ℕ)
    (h : ∀ ℓ > N, ℓ.Prime →
      ∀ {B : Type v} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B],
      Nat.card B = ℓ → ∀ ψ : Classes p →+ B, Continuous ψ → θ.ker ≤ ψ.ker → ψ = 0) :
    EtaleTrivial p θ := by
  let Q (ℓ : ℕ) := QuotientAddGroup.mk' (primeToTorsion T ℓ)
  let φ (ℓ : ℕ) := (Q ℓ).comp θ
  have hD (ℓ : ℕ) : DiscreteTopology (T ⧸ primeToTorsion T ℓ) :=
    QuotientAddGroup.discreteTopology (isOpen_discrete _)
  have hk (ℓ : ℕ) : θ.ker ≤ (φ ℓ).ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hx, map_zero]
  have hφ (ℓ : ℕ) : Continuous (φ ℓ) := QuotientAddGroup.continuous_mk.comp hc
  have hi (ℓ : ℕ) (hℓ : ℓ.Prime) : Interpolates p (φ ℓ) (𝟙 X) := by
    have hp := isAddPGroup_quotient_primeToTorsion ht hℓ
    have hq : IsAddTorsion (T ⧸ primeToTorsion T ℓ) := by
      intro x
      obtain ⟨n, hn⟩ := hp x
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, pow_pos hℓ.pos n, hn⟩
    exact interpolates_of_tame_primary p hq _ (hφ ℓ) (hw.trans (hk ℓ)) hℓ
      (fun a => hp (φ ℓ a))
  let ι := {ℓ : Fin (N + 1) // ℓ.val.Prime}
  apply etaleTrivial_of_finite_detection θ
    (B := fun i : ι => T ⧸ primeToTorsion T i.val.val)
    (fun i => φ i.val.val) (fun i => hi _ i.property)
  intro a ha
  apply eq_zero_of_mem_primeToTorsion
  intro ℓ hℓ
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change φ ℓ a = 0
  by_cases hm : ℓ ≤ N
  · exact ha ⟨⟨ℓ, Nat.lt_succ_of_le hm⟩, hℓ⟩
  have hz : φ ℓ = 0 := by
    apply eq_zero_of_no_prime_quotient hℓ _ (hφ ℓ) (hi ℓ hℓ)
      (isAddPGroup_quotient_primeToTorsion ht hℓ)
    intro B _ _ _ _ hB ψ hψ he
    exact h ℓ (lt_of_not_ge hm) hℓ hB ψ hψ ((hk ℓ).trans he)
  rw [hz, AddMonoidHom.zero_apply]

end HigherDimensionalClassFieldTheory.Wiesend
