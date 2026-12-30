/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFamilyKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TamePrime
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.SplitCartier
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeDescent

/-! # Finite prime support of characters trivial along a section -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open EtaleFundamentalGroups.CartierBoundary
open ProCGroups.Abelian

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {S Y A : Scheme.{u}} [IsIntegral S] [IsIntegral Y] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 _)

include r in
omit [IsSeparated r] [QuasiCompact r] in
private theorem prime_value_eq {T : Type v} [AddCommGroup T] [Finite T]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hT : Nat.card T = ℓ) (y : Spec (.of Ω) ⟶ Y)
    (ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(y)) →+ T)
    (hm : Nat.card (abelianFundamentalGroupHom y f (y ≫ f)).toMonoidHom.ker < ℓ)
    {F : Type u} [Field F] [Finite F] (a b : Spec (.of F) ⟶ Y) (he : a ≫ f = b ≫ f) :
    ψ (Additive.ofMul (fieldPointFrobenius y a)) =
      ψ (Additive.ofMul (fieldPointFrobenius y b)) := by
  let K := (abelianFundamentalGroupHom y f (y ≫ f)).toMonoidHom.ker
  have : Finite K := finite_abelian_kernel_curve_family r f y (y ≫ f)
  let g : K := ⟨fieldPointFrobenius y a / fieldPointFrobenius y b, by
    rw [MonoidHom.mem_ker, map_div]
    change abelianFundamentalGroupHom y f (y ≫ f) _ /
      abelianFundamentalGroupHom y f (y ≫ f) _ = 1
    rw [fieldPointFrobenius_map, fieldPointFrobenius_map, he, div_self']⟩
  have hg : g.val ^ Nat.card K = 1 := congrArg Subtype.val (pow_card_eq_one' (x := g))
  have hc : Nat.Coprime (Nat.card K) (Nat.card T) := by
    rw [hT, Nat.coprime_comm]
    exact hℓ.coprime_iff_not_dvd.mpr (fun hd => hm.not_ge (Nat.le_of_dvd Nat.card_pos hd))
  rw [← sub_eq_zero, ← map_sub]
  change ψ (Additive.ofMul g.val) ∈ (⊥ : AddSubgroup T)
  apply mem_of_coprime_nsmul _ card_nsmul_eq_zero' hc
  rw [AddSubgroup.mem_bot, ← map_nsmul, ← ofMul_pow, hg, ofMul_one, map_zero]

omit [QuasiCompact j] [IsOpenImmersion j] in
private theorem lift_field_values {U : Scheme.{u}} [IsIntegral U]
    (q : A ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q]
    (e : A ≅ U) (i : U ⟶ Y) (he : e.hom ≫ i = j) (z : Spec (.of Ω) ⟶ U)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (θ : Classes q →+ T) (hi : Interpolates q θ (𝟙 A))
    (hN : ∀ a : π₁ᵉᵗ(z) →ₜ* Multiplicative T,
      ∃ χ : π₁ᵉᵗ(z ≫ i) →ₜ* Multiplicative T, χ.comp (fundamentalGroupHom i z) = a) :
    ∃ η : Additive (TopologicalAbelianization π₁ᵉᵗ(z ≫ i)) →+ T,
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ A),
        η (Additive.ofMul (fieldPointFrobenius (z ≫ i) (x ≫ j))) = θ (fieldClass q x) := by
  have hi' : Interpolates q θ (e.inv ≫ 𝟙 A) := Interpolates.comp hi e.inv
  obtain ⟨ψ, hc, hx⟩ := hi' _ z
  let b : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative T :=
    ⟨ψ.toMultiplicativeRight, hc⟩
  obtain ⟨χ, hχ⟩ := hN (b.comp (TopologicalAbelianization.mkₜ _))
  let η := (TopologicalAbelianization.lift χ).toMonoidHom.toAdditiveLeft
  refine ⟨η, ?_⟩
  intro F _ _ x
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z (x ≫ e.hom)
  have ha := (hg.map i).abelian
  rw [Category.assoc, show e.hom ≫ i = j from he] at ha
  have hc' := congrArg Multiplicative.toAdd (DFunLike.congr_fun hχ g)
  have hx' := hx (x ≫ e.hom)
  rw [Category.comp_id, Category.assoc, e.hom_inv_id, Category.comp_id] at hx'
  rw [← ha]
  exact hc'.trans ((congrArg (fun t => ψ (Additive.ofMul t)) hg.abelian).trans hx')

include hs in
/-- On an open curve family with split boundary, a character of
sufficiently large prime order which kills the section is zero.
The bound works for all discrete groups of the indicated order. -/
theorem exists_prime_support_bound (hb : HasSplitBoundary f j) :
    ∃ N : ℕ, ∀ ℓ > N, ℓ.Prime →
      ∀ {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T] [Finite T],
      Nat.card T = ℓ → ∀ θ : Classes (j ≫ f ≫ r) →+ T, Continuous θ →
        wildSubgroup (j ≫ f ≫ r) ≤ θ.ker →
        (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
          θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0) → θ = 0 := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ r)
  obtain ⟨D, e, he⟩ := hb.exists_cartier
  have : IsIntegral D.val.supportComplement.toScheme := IsIntegral.of_isIso e.hom
  let U := D.val.supportComplement
  obtain ⟨L, _, _, ⟨z⟩⟩ : ∃ (L : Type u) (_ : Field L) (_ : IsSepClosed L),
      Nonempty (Spec (.of L) ⟶ U) :=
    ⟨_, inferInstance, inferInstance,
      ⟨U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)⟩⟩
  let y := z ≫ U.ι
  have hpd := exists_prime_descent_bound.{u, v} (f ≫ r) D z
  obtain ⟨N, hN⟩ := hpd
  refine ⟨max N (Nat.card (abelianFundamentalGroupHom y f (y ≫ f)).toMonoidHom.ker), ?_⟩
  intro ℓ h hℓ T _ _ _ _ hT θ hθ hw hσ
  have hi := interpolates_of_tame_primary (j ≫ f ≫ r) isAddTorsion_of_finite θ hθ hw hℓ
    (fun a => ⟨1, by rw [pow_one, ← hT]; exact card_nsmul_eq_zero'⟩)
  obtain ⟨hn, hm⟩ := max_lt_iff.mp h
  have hd := hN ℓ hn hℓ (T := Multiplicative T) (show Nat.card T ∣ ℓ from hT.dvd)
  have ha := lift_field_values (U := D.val.supportComplement.toScheme) (Ω := L) (T := T)
    j (j ≫ f ≫ r) e D.val.supportComplement.ι he z
  have hx := ha θ hi
  obtain ⟨η, hv⟩ := hx hd
  apply continuous_hom_ext (j ≫ f ≫ r) hθ continuous_zero
  intro x
  have := (j ≫ f ≫ r).finite_residueField_of_closed x
  rw [← fieldClass_fromSpecResidueField]
  let a : Spec (.of (A.residueField x.val)) ⟶ A := A.fromSpecResidueField x.val
  let w := a ≫ j ≫ f
  change θ (fieldClass (j ≫ f ≫ r) a) = 0
  rw [← hv, ← hσ w, ← hv]
  apply prime_value_eq r f hℓ hT y η hm
  rw [Category.assoc, Category.assoc, Category.assoc, hs, Category.comp_id]

end HigherDimensionalClassFieldTheory.Wiesend
