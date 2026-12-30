/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEffectivity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataExponent
public import Nyll.ProCGroups.Abelian.PrimaryExponent
import Nyll.EtaleFundamentalGroups.Frobenius.Cyclotomic

/-! # Uniform primary exponents from open sets of Frobenius elements -/

public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.ProC.OpenNormalSubgroup ProCGroups.Abelian

namespace AbelianDatum

variable [IsIntegral X] (h : AbelianDatum p D) (hX : IsRegular X)
    {z : Spec (.of Ω) ⟶ X} {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : D.IsPrimary ℓ)

include h hX hℓ hp in
/-- No affineness or dimension hypothesis is required for a primary bound. -/
theorem bound_of_fibre {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ) (c : G) {r : ℕ} (hr : 0 < r)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → δ g = c → D.After r x) : ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  obtain ⟨U, ha, hu, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  have : IsAffine U.toScheme := ha
  have := isIntegral_of_isOpenImmersion U.ι
  have := p.arithmetic_noetherian
  have := isNormal_of_isRegular X hX
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  have := isNormal_of_isRegular _ (hX.restrict U)
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  let s := (nonempty_fiber_iso (y ≫ U.ι) z).some
  let τ := pullbackQuotient δ U.ι y s
  have ht : Function.Surjective τ := hs.comp
    (s.conjAut.surjective.comp (fundamentalGroupHom_surjective_of_isOpenImmersion U.ι y))
  have hU := h.pull (U.ι ≫ p) U.ι
  have h' : ∃ m : ℕ, (D.pull U.ι).Exponent (ℓ ^ m) := by
    by_cases hd : 0 < topologicalKrullDim U.toScheme
    · apply SplittingRule.IsPrimary.bound (SplittingRule.IsPrimary.pull hp U.ι) hU.points hℓ
        (Nat.mul_pos (Nat.card_pos (α := G)) hr).ne'
      refine hU.exponent_of_fibre (hX.restrict U) τ ht c r ?_ hd
      intro E _ _ x g hg he
      rw [SplittingRule.after_pull]
      exact hb _ _ ((hg.map U.ι).conjAut z s) he
    obtain ⟨N, hn⟩ := hU.effective_of_dimension_zero y (le_of_not_gt hd)
    have hd' := dense_fieldFrobeniusElements_normal (U.ι ≫ p) y
    obtain ⟨m, hm⟩ := hn.primary_exponent hd' (SplittingRule.IsPrimary.pull hp U.ι) hℓ
    exact ⟨m, (hn.exponent_iff hd' _).mpr hm⟩
  obtain ⟨m, hm⟩ := h'
  refine ⟨m, h.exponent_of_open hX U hu ?_⟩
  intro E _ _ x hx
  let b := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have he : b ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  rw [← he]
  exact (D.after_pull _ _ b).mp (hm b)

include h hX hℓ hp in
theorem bound_of_open (U : Set π₁ᵉᵗ(z)) (ho : IsOpen U) (hu : U.Nonempty)
    {r : ℕ} (hr : 0 < r)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → g ∈ U → D.After r x) : ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  obtain ⟨g, hg⟩ := hu
  have hv : IsOpen ((fun b => b * g) ⁻¹' U) := ho.preimage (continuous_id.mul continuous_const)
  have h1 : 1 ∈ (fun b => b * g) ⁻¹' U := show 1 * g ∈ U from (one_mul g).symm ▸ hg
  obtain ⟨N, hn⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one hv h1
  refine h.bound_of_fibre hX hℓ hp (quotientProj N) (quotientProj_surjective N)
    (quotientProj N g) hr ?_
  intro E _ _ t γ hγ he
  have hmem : γ / g * g ∈ U := hn (quotientProj_eq_quotientProj_iff.mp he)
  rw [div_mul_cancel] at hmem
  exact hb t γ hγ hmem

include h hX hℓ hp in
/-- A split boundary may contribute the order of the field units.
Cyclotomic detection controls this extra factor on a smaller open. -/
theorem bound_of_residue_multiple (huℓ : IsUnit (ℓ : Γ(X, ⊤))) {d : ℕ}
    (U : Set π₁ᵉᵗ(z)) (ho : IsOpen U) (hu : U.Nonempty)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → g ∈ U → D.After (ℓ ^ d * (Nat.card E - 1)) x) :
    ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  have := isNormal_of_isRegular X hX
  obtain ⟨a, ⟨F, _, _, y, hy⟩, ha⟩ :=
    (dense_fieldFrobeniusElements_normal p z).exists_mem_open ho hu
  let m := Nat.card F
  have hl : Nat.card F < ℓ ^ m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hℓ.two_le m)
  let := Fintype.ofFinite F
  have hpos : 0 < Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hn : IsUnit ((ℓ ^ m : ℕ) : Γ(X, ⊤)) := by rw [Nat.cast_pow]; exact huℓ.pow _
  let f := X.toSpecΓ
  obtain ⟨V, hv, he⟩ := exists_open_cyclotomic (z ≫ f) (ℓ ^ m) hn
  have hv' : (U ∩ (fundamentalGroupHom f z) ⁻¹' V).Nonempty := by
    refine ⟨a, ha, ?_⟩
    exact (he _ _ (hy.map f)).mpr (fun hd => hl.not_ge
      ((Nat.le_of_dvd hpos hd).trans (Nat.sub_le _ _)))
  refine h.bound_of_open hX hℓ hp _ (ho.inter (hv.preimage (fundamentalGroupHom f z).continuous))
    hv' (pow_pos hℓ.pos (d + m)) ?_
  intro E _ _ x g hg hx
  have hm : ¬ℓ ^ m ∣ Nat.card E - 1 := (he _ _ (hg.map f)).mp hx.2
  obtain ⟨r, hr⟩ := hp x
  let H := SplittingRule.HasPoints.atPoint h.points x
  let : IsCyclic (π₁ᵉᵗ(ξ₀ E) ⧸ H.toSubgroup) := cyclic_point_quotient H
  let : CommGroup (π₁ᵉᵗ(ξ₀ E) ⧸ H.toSubgroup) := IsCyclic.commGroup
  obtain ⟨b, hb'⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  have eq (n : ℕ) : D.After n x ↔ n • Additive.ofMul (quotientProj H b) = 0 := by
    rw [SplittingRule.HasPoints.after_iff h.points x hb', ← ofMul_pow, ← map_pow]
    exact quotientProj_eq_one_iff.symm
  apply (eq _).mpr
  apply primary_nsmul_of_not_dvd hℓ ⟨r, (eq _).mp hr⟩ hm
  rw [← mul_smul]
  exact (eq _).mp (hb x g hg hx.1)

end AbelianDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
