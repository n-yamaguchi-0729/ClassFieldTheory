/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianPowerAction
public import Nyll.EtaleFundamentalGroups.Frobenius.Powers
public import Nyll.ProCGroups.Abelian.InvariantCharacterComparison

/-! # Frobenius bounds from a finite quotient of the base

An action on one finite geometric quotient controls the exponent of
every primary Frobenius-invariant character. It is enough for a Frobenius
element to have a prescribed conjugacy class in the base quotient.
-/

@[expose] public section

universe u v

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {A : Type v} [CommGroup A] [TopologicalSpace A]

/-- Every finite-field-valued point giving a Frobenius in the chosen
conjugacy class has the specified bound on its geometric characters.
The arithmetic fibre and the algebraic closure may be chosen arbitrarily. -/
def BoundsFibreFrobenius (A : Type v) [CommGroup A] [TopologicalSpace A]
    {X S : Scheme.{u}} [IsIntegral S] (f : X ⟶ S) {Λ : Type u} [Field Λ] [IsSepClosed Λ]
    (b : Spec (.of Λ) ⟶ S)
    {Q : Type*} [Group Q] [TopologicalSpace Q] (δ : π₁ᵉᵗ(b) →ₜ* Q)
    (c : Q) (ℓ s : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (w : Spec (.of k) ⟶ S) (γ : π₁ᵉᵗ(b)),
    IsFieldFrobenius b w γ → IsConj c (δ γ) →
    ∀ (T : Scheme.{u}) (q : T ⟶ Spec (.of k)) [IsProper q] [GeometricallyConnected q]
      (i : T ⟶ X), IsPullback i q f w →
    ∀ (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L] [IsAlgClosed L]
      (y : GeometricPoint (Limits.pullback (ξ k L) q)),
      let := QuasiCompact.compactSpace_of_compactSpace q
      let := quasiSeparatedSpace_of_quasiSeparated q
      let := GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ k L) q)
      let := Fintype.ofFinite k
      let F := geometricAbelianGaloisAction k L T q y.hom
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L)
      ∀ χ : TopologicalAbelianization π₁ᵉᵗ(y.hom) →ₜ* A, (∀ a, χ (F a) = χ a) →
        ∀ m : ℕ, (∀ a, χ a ^ ℓ ^ m = 1) → ∀ a, χ a ^ ℓ ^ s = 1

/-- A reference action with a known invariant-character bound transfers
to all fibres with the prescribed Frobenius conjugacy class. -/
theorem boundsFibreFrobenius_of_relative_action
    {X S : Scheme.{u}} [ConnectedSpace X] [IsIntegral S]
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) {Λ : Type u} [Field Λ] [IsSepClosed Λ]
    (b : Spec (.of Λ) ⟶ S)
    (V : FiniteEtale X) [IsGalois V] (v : (fiber (b ≫ s)).obj V)
    (ℓ d : ℕ) (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients
        ((pullback (Limits.pullback.fst f t.hom)).obj V) (ℓ ^ (d + 1)))
    {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] (F : MulAut B) (hF : InvariantPowerBound A F ℓ d)
    (g : π₁ᵉᵗ(b)) :
    let n := ℓ ^ (d + 1)
    let p := pointedFundamentalGroupHom f (b ≫ s) b
      (by rw [Category.assoc, hs, Category.comp_id])
    let U := galoisPointStabilizer V (b ≫ s) v
    let δ := relativeBaseQuotient p U (fundamentalGroupHom s b)
    let ρ := quotientConjugationAbelianModPower (relativeKernelImage p U) n
    ∀ e : (B ⧸ (powMonoidHom (α := B) n).range) ≃* abelianModPower (relativeKernelImage p U) n,
      (∀ x, e (powerQuotientAction n F x) = ρ (δ g) (e x)) →
      BoundsFibreFrobenius A f b δ (δ g) ℓ d := by
  intro n p U δ ρ e he k _ _ w γ hγ hc T q _ _ i hi L _ _ _ _ y _ _ _ _ F' χ hχ m hm
  obtain ⟨t, ht⟩ := hγ.exists_path L
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hσ : t.conjAut (fieldSourceAbsoluteGaloisHom k L w σ) = γ := ht
  obtain ⟨e', he'⟩ := exists_abelianModPower_equiv_of_arithmetic_fibre
    f s hs b V v n h L w q i hi y t
  have h' (x) : e' (powerQuotientAction n F' x) = ρ (δ γ) (e' x) := by
    rw [← hσ]
    exact he' σ x
  have : Finite (abelianModPower (relativeKernelImage p U) n) :=
    Finite.of_surjective _ (abelianModPowerMk_surjective (G := relativeKernelImage p U) n)
  exact InvariantPowerBound.of_common_finite_action F F' ℓ d hF ρ hc e e' he h'
    χ.toMonoidHom hχ m hm

end AlgebraicGeometry.FiniteEtale
