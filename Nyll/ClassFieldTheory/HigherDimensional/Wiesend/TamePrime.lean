/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RootedInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SplitInduction
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SplitExponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TamePrimary
import Nyll.ProCGroups.Abelian.FiniteCharacterRange

/-! # Primary tame reciprocity in arbitrary dimension -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] {T : Type v} [AddCommGroup T] [TopologicalSpace T]
    [DiscreteTopology T] {ℓ : ℕ}

private theorem interpolates_split_prime {S Y A : Scheme.{u}} [IsIntegral S] [IsAffine S]
    [IsIntegral Y] [IsIntegral A] (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r]
    [QuasiCompact r] (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (hb : HasSplitBoundary f j) (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 _)
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    (hw : wildSubgroup (j ≫ f ≫ r) ≤ θ.ker)
    (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : k)) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    {d : ℕ} [SmoothOfRelativeDimension d r] (ih : AffineTests (j ≫ f ≫ r) θ d)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0) :
    Interpolates (j ≫ f ≫ r) θ (𝟙 A) := by
  obtain ⟨m, hm⟩ := exists_split_exponent r f j s hs ht θ hp hσ hℓ hθ hw hb
  exact interpolates_split_invertible r f j ht θ hθ ih
    (n := ℓ ^ m) (by rw [Nat.cast_pow]; exact hu.pow _) hm hb

/-- All primary tame characters interpolate. No uniform exponent is
assumed and the prime may equal the characteristic. -/
theorem interpolates_of_tame_primary (ht : IsAddTorsion T)
    (θ : Classes p →+ T) (hθ : Continuous θ) (hw : wildSubgroup p ≤ θ.ker)
    (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) :
    Interpolates p θ (𝟙 X) := by
  by_cases h : ℓ = ringChar k
  · subst ℓ
    exact interpolates_of_tame_characteristic p ht θ hθ hw hp
  have hu : IsUnit (ℓ : k) := by
    rw [isUnit_iff_ne_zero, Ne, ringChar.spec]
    intro hd
    exact h (((Nat.dvd_prime hℓ).mp hd).resolve_left (CharP.prime_ringChar k).ne_one).symm
  apply OpenFamilyStep.interpolates p ht θ hθ
  apply SplitFamilyStep.openFamilyStep p ht θ hθ
  intro d ih S Y A _ _ _ _ r _ _ _ f _ _ _ j _ _ hb s hs a ha hσ
  have : Smooth r := SmoothOfRelativeDimension.smooth d r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  let q := j ≫ f ≫ r
  let ψ := θ.comp (mapClasses q p a ha)
  have hc : Continuous ψ := hθ.comp (continuous_mapClasses _ _ _ _)
  have hv : wildSubgroup q ≤ ψ.ker :=
    fun _ hx => hw (wildSubgroup_le_comap_mapClasses q p a ha hx)
  have hψ : ∀ b, ∃ m : ℕ, ℓ ^ m • ψ b = 0 := fun b => hp (mapClasses q p a ha b)
  have ih' : AffineTests q ψ d := AffineTests.map p θ ih q a ha
  apply interpolates_of_mapClasses p q a ha ht θ hθ
  apply Interpolates.etaleTrivial q
  apply interpolates_split_prime r f j hb s hs ht ψ hc hv hℓ hu hψ ih'
  intro F _ _ w
  exact (congrArg θ (mapClasses_fieldClass q p a ha (w ≫ s))).trans (hσ w)

variable (z : Spec (.of Ω) ⟶ X)

local notation "A" => TameClasses p
local notation "d" => tameDegree p
local notation "ρ" => tameReciprocity p z

/-- Any primary tame character extends uniquely to the abelian tame
fundamental group. -/
theorem tame_primary_extension (φ : A →+ T) (ht : IsAddTorsion T)
    (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • φ a = 0) :
    ∃! ψ : Additive (TameAbelian p z) →+ T,
      Continuous ψ ∧ ψ.comp ρ = φ := by
  apply tame_extension_of_interpolates p z φ
  refine interpolates_of_tame_primary p ht (φ.comp (tameQuotient p))
    ((continuous_of_discreteTopology (f := φ)).comp (continuous_tameQuotient p)) ?_ hℓ
    (fun a => hp (tameQuotient p a))
  intro a ha
  change φ (tameQuotient p a) = 0
  rw [show tameQuotient p a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero]

/-- Every primary part of the tame degree kernel is finite and injects
into the tame abelian fundamental group. -/
theorem finite_tame_primary (hℓ : ℓ.Prime) :
    Finite (AddCommGroup.primaryComponent (d).ker ℓ) ∧
      Function.Injective (((ρ).comp (d).ker.subtype).comp
        (AddCommGroup.primaryComponent (d).ker ℓ).subtype) := by
  apply finite_tame_primary_of_extensions p z hℓ
  intro H hp
  have : DiscreteTopology (A ⧸ H) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  have ht : IsAddTorsion (A ⧸ H) := by
    intro x
    obtain ⟨n, hn⟩ := hp x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, pow_pos hℓ.pos n, hn⟩
  exact (tame_primary_extension p z (QuotientAddGroup.mk' H) ht hℓ
    (fun a => hp (QuotientAddGroup.mk' H a))).exists

open ProCGroups.Abelian in
/-- Primary characters already separate all tame classes, including
those of nonzero degree. -/
theorem injective_tameReciprocity : Function.Injective ρ := by
  apply (injective_iff_map_eq_zero ρ).mpr
  intro x hx
  by_contra h
  obtain ⟨ℓ, hℓ, χ, hχ, _, hne⟩ := exists_primary_character_of_notMem
    (show x ∉ (⊥ : AddSubgroup A) from h)
  let : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  obtain ⟨ψ, ⟨_, he⟩, _⟩ := tame_primary_extension p z χ isAddTorsion_rationalCircle hℓ hχ
  exact hne (by rw [← he, AddMonoidHom.comp_apply, hx, map_zero])

end HigherDimensionalClassFieldTheory.Wiesend
