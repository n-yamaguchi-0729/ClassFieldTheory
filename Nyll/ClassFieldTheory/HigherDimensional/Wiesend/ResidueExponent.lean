/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Exponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ConstantDegree
public import Nyll.ProCGroups.Abelian.PrimaryExponent
import Nyll.EtaleFundamentalGroups.Frobenius.Smooth

/-! # Bounded residual exponents on a nonempty open set of Frobenius elements -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open ClassFormation ProCGroups.ProC.OpenNormalSubgroup

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

omit [QuasiCompact p] in
/-- The degree of a finite-field Frobenius is the residue extension degree. -/
theorem degree_of_frobenius {E : Type u} [Field E] [Finite E]
    (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)) (h : IsFieldFrobenius z x g) :
    ∃ n : ℕ, 0 < n ∧ Nat.card E = Nat.card k ^ n ∧
      (profiniteDegree p z (TopologicalAbelianization.mk π₁ᵉᵗ(z) g)).toAdd = ((n : ℤ) : ZHat) := by
  let : Algebra k E := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have he : Spec.algebraMap k E = x ≫ p := Spec.map_preimage _
  have : Module.Finite k E := Module.Finite.of_finite
  refine ⟨Module.finrank k E, Module.finrank_pos, Module.natCard_eq_pow_finrank, ?_⟩
  have h' := profiniteDegree_reciprocity p z (fieldClass p x)
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint p x
  rw [reciprocity_fieldClass, ← h.abelian] at h'
  exact h'.trans (congrArg (fun n : ℤ => (n : ZHat))
    ((degree_cycles p _).trans (degree_fieldPoint p x he.symm)))

include p in
omit [QuasiCompact p] in
/-- Inside any nonempty open of the fundamental group we can impose a
degree congruence which bounds the ℓ-part of the field units. -/
theorem exists_open_residue_bound {ℓ : ℕ} (hℓ : ℓ.Prime)
    (U : Set π₁ᵉᵗ(z)) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ (m : ℕ) (V : Set π₁ᵉᵗ(z)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
        IsFieldFrobenius z x g → g ∈ V → ¬ℓ ^ m ∣ Nat.card E - 1 := by
  obtain ⟨a, ⟨F, _, _, y, hy⟩, ha⟩ :=
    (dense_fieldFrobeniusElements_smooth p z).exists_mem_open ho hu
  obtain ⟨d, hd, _, he⟩ := degree_of_frobenius p z y a hy
  let := Fintype.ofFinite k
  have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨m, N, hN, hm⟩ :=
    exists_residue_order_bound hℓ hq hd
  let r := zHatReduction N hN
  let f (g : π₁ᵉᵗ(z)) := r (profiniteDegree p z (TopologicalAbelianization.mk π₁ᵉᵗ(z) g)).toAdd
  have hf : Continuous f := r.continuous.comp
    ((profiniteDegree p z).continuous.comp (TopologicalAbelianization.mkₜ _).continuous)
  have : NeZero N := ⟨hN.ne'⟩
  have hcast (n : ℕ) : r ((n : ℤ) : ZHat) = n := by
    rw [show r = zHatReduction N hN from rfl, zHatReduction_intCast, Int.cast_natCast]
  refine ⟨m, U ∩ f ⁻¹' {↑d}, ho.inter ((isOpen_discrete _).preimage hf),
    ⟨a, ha, (congrArg r he).trans (hcast d)⟩, Set.inter_subset_left, ?_⟩
  intro E _ _ x g hg hv
  obtain ⟨n, hn, hq, he'⟩ := degree_of_frobenius p z x g hg
  rw [hq]
  exact hm n hn (((congrArg r he').trans (hcast n)).symm.trans hv.2)

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes p →+ T) (hc : Continuous θ)
    {ℓ d : ℕ} (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)

include ht hc hp in
/-- A bound up to the order of the field units on any nonempty open of
Frobenius elements implies one primary bound on the entire class group. -/
theorem exists_exponent_of_residue_multiple (hd : 0 < topologicalKrullDim X) (hℓ : ℓ.Prime)
    (U : Set π₁ᵉᵗ(z)) (ho : IsOpen U) (hu : U.Nonempty)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → g ∈ U → ℓ ^ d • (Nat.card E - 1) • θ (fieldClass p x) = 0) :
    ∃ a : ℕ, ∀ x, ℓ ^ a • θ x = 0 := by
  obtain ⟨m, V, hv, ⟨g, hg⟩, hVU, hm⟩ := exists_open_residue_bound p z hℓ U ho hu
  have hv' : IsOpen ((fun b => b * g) ⁻¹' V) := hv.preimage (continuous_id.mul continuous_const)
  have h1 : 1 ∈ (fun b => b * g) ⁻¹' V := show 1 * g ∈ V from (one_mul g).symm ▸ hg
  obtain ⟨N, hn⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one hv' h1
  let c := Nat.card (π₁ᵉᵗ(z) ⧸ (N : Subgroup π₁ᵉᵗ(z)))
  have hc' : 0 < c := Nat.card_pos
  have hl : c < ℓ ^ c := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hℓ.two_le c)
  have h (x) : (c * ℓ ^ (d + m)) • θ x = 0 := by
    refine nsmul_eq_zero_of_frobenius_fibre p hd ht θ hc (quotientProj N)
      (quotientProj_surjective N) (quotientProj N g) _ ?_ x
    intro E _ _ t γ hγ he
    have hmem : γ / g * g ∈ V := hn (quotientProj_eq_quotientProj_iff.mp he)
    rw [div_mul_cancel] at hmem
    exact primary_nsmul_of_not_dvd hℓ (hp _) (hm t γ hγ hmem) (hb t γ hγ (hVU hmem))
  refine ⟨d + m + c, fun x => primary_nsmul_of_not_dvd hℓ (hp x)
    (fun hdiv => hl.not_ge (Nat.le_of_dvd hc' hdiv)) ?_⟩
  rw [← mul_smul, Nat.mul_comm]
  exact h x

end HigherDimensionalClassFieldTheory.Wiesend
