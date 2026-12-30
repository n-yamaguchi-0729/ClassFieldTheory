/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyExponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFibre
import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFrobeniusBound
import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopySequenceMaps
import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Bounds on open families using the proper geometric monodromy -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X S A : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) {ℓ d : ℕ}
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0)

include hs ht hp hσ in
omit [IsIntegral X] [IsIntegral A] in
/-- At a single Frobenius class the proper bound applies whenever the
restriction to this particular fibre is unramified at infinity. -/
theorem nsmul_zero_of_fibreUnits {Q : Type*} [Group Q] [TopologicalSpace Q]
    {b : Spec (.of Ω) ⟶ S} {δ : π₁ᵉᵗ(b) →ₜ* Q} {c : Q}
    (h : BoundsFibreFrobenius (Multiplicative T) f b δ c ℓ d)
    {E : Type u} [Field E] [Finite E] (t : Spec (.of E) ⟶ A) (γ : π₁ᵉᵗ(b))
    (hγ : IsFieldFrobenius b ((t ≫ j) ≫ f) γ) (hc : IsConj c (δ γ))
    (hu : FibreUnits r f j θ ((t ≫ j) ≫ f)) :
    ℓ ^ d • θ (fieldClass (j ≫ f ≫ r) t) = 0 := by
  obtain ⟨Y, _, q, _, _, _, i, u, _, χ, a, hi, hv, _, _, hχ, hr, _, he⟩ :=
    exists_open_fibre_character r f j θ ht s hs t hu (hσ _)
  obtain ⟨m, hm⟩ := uniform_primary_order (ℓ := ℓ) χ (by
    intro g
    obtain ⟨y, hy⟩ := hr g
    rw [hy]
    exact hp y)
  have h1 := h.arithmetic (L := AlgebraicClosure E) ((t ≫ j) ≫ f) γ hγ hc q i hi u hv χ hχ m hm a
  rw [← he, ← toAdd_pow, h1]
  rfl

include r in
omit [IsSeparated r] [QuasiCompact r] [IsProper f] [QuasiCompact j] in
theorem open_family_surjective (z : Spec (.of Ω) ⟶ A) :
    Function.Surjective ((fundamentalGroupHom f (z ≫ j)).comp (fundamentalGroupHom j z)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ r)
  have := Smooth.isNormalIntegral_of_isIntegral (f ≫ r)
  exact (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected f (z ≫ j)).comp
    (fundamentalGroupHom_surjective_of_isOpenImmersion j z)

include r f j in
omit [Finite k] [IsIntegral X] [IsSeparated r] [QuasiCompact r] [IsProper f]
  [GeometricallyConnected f] [QuasiCompact j] in
theorem positive_open_family_dim : 0 < topologicalKrullDim A := by
  obtain ⟨m, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace r
  have := smoothOfRelativeDimension_comp 1 m f r
  have := smoothOfRelativeDimension_comp 0 (1 + m) j (f ≫ r)
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension (j ≫ f ≫ r) (0 + (1 + m))]
  exact Nat.cast_pos.mpr (by omega)

include hs ht in
/-- The Frobenius bound gives one exponent for all normalized
vertical characters with primary values. -/
theorem exists_uniform_vertical_exponent (hℓ : ℓ.Prime)
    (z : Spec (.of Ω) ⟶ A)
    (h : HasFrobeniusBoundQuotient.{u, v} f ((z ≫ j) ≫ f) ℓ d) :
    ∃ n : ℕ, 0 < n ∧ ∀ θ : Classes (j ≫ f ≫ r) →+ T, Continuous θ →
      VerticalUnits (j ≫ f ≫ r) θ (j ≫ f) →
      (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
        θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0) →
      (∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) → ∀ a, n • θ a = 0 := by
  obtain ⟨Q, _, _, _, _, δ, c, hδ, hbound⟩ := h
  let g := (fundamentalGroupHom f (z ≫ j)).comp (fundamentalGroupHom j z)
  have hd := positive_open_family_dim r f j
  refine ⟨Nat.card Q * ℓ ^ d, Nat.mul_pos Nat.card_pos (pow_pos hℓ.pos d), ?_⟩
  intro θ hθ hu hσ hp
  refine nsmul_eq_zero_of_frobenius_fibre (j ≫ f ≫ r) hd ht θ hθ (δ.comp g)
      (hδ.comp (open_family_surjective r f j z)) c (ℓ ^ d) ?_
  intro E _ _ t γ hγ hc
  exact nsmul_zero_of_fibreUnits r f j s hs ht θ hp hσ (hbound _) t _
    ((hγ.map j).map f) (hc ▸ IsConj.refl _) (hu.fibre r f j θ _)

include hs ht hp hσ in
/-- A bound for an individual normalized primary character. -/
theorem exists_vertical_exponent (hℓ : ℓ.Prime) (hθ : Continuous θ)
    (hu : VerticalUnits (j ≫ f ≫ r) θ (j ≫ f))
    (z : Spec (.of Ω) ⟶ A)
    (h : HasFrobeniusBoundQuotient.{u, v} f ((z ≫ j) ≫ f) ℓ d) :
    ∃ n : ℕ, 0 < n ∧ ∀ a, n • θ a = 0 := by
  obtain ⟨n, hn, he⟩ := exists_uniform_vertical_exponent r f j s hs ht hℓ z h
  exact ⟨n, hn, he θ hθ hu hσ hp⟩

end HigherDimensionalClassFieldTheory.Wiesend
