/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Exponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FibreCharacter
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.FamilyFrobenius
import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFrobeniusBound
import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopySequenceMaps

/-! # Uniform bounds for characters of a pointed smooth proper curve family -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    {ℓ : ℕ}

/-- A continuous primary character on a compact group has a common prime power bound. -/
theorem uniform_primary_order {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (χ : G →ₜ* Multiplicative T)
    (hp : ∀ g, ∃ m : ℕ, ℓ ^ m • (χ g).toAdd = 0) :
    ∃ m : ℕ, ∀ g, χ g ^ ℓ ^ m = 1 := by
  have : Finite (Set.range χ) := (isCompact_range χ.continuous).finite_of_discrete.to_subtype
  have h (y : Set.range χ) : ∃ m : ℕ, ℓ ^ m • y.val.toAdd = 0 := by
    obtain ⟨g, hg⟩ := y.property
    rw [← hg]
    exact hp g
  choose m hm using h
  obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
  refine ⟨n, fun g => Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow]
  let y : Set.range χ := ⟨χ g, g, rfl⟩
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero (hm y)).trans
      (pow_dvd_pow ℓ (hn (Set.mem_range_self y))))

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) (ht : IsAddTorsion T)
    (θ : Classes (f ≫ r) →+ T) (hθ : Continuous θ)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (f ≫ r) (w ≫ s)) = 0)

include hs ht hθ hσ in
/-- The Frobenius bound on invariant geometric characters bounds all
primary values over the distinguished conjugacy class. Chebotarev on
a single detecting curve then bounds the entire character. -/
theorem exists_family_exponent (hℓ : ℓ.Prime)
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) (z : Spec (.of Ω) ⟶ X) {d : ℕ}
    (h : HasFrobeniusBoundQuotient.{u, v} f (z ≫ f) ℓ d) :
    ∃ n : ℕ, 0 < n ∧ ∀ a, n • θ a = 0 := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hd : 0 < topologicalKrullDim X := by
    obtain ⟨m, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace r
    have := smoothOfRelativeDimension_comp 1 m f r
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension (f ≫ r) (1 + m)]
    exact Nat.cast_pos.mpr (Nat.add_pos_left Nat.one_pos m)
  obtain ⟨Q, _, _, _, _, δ, c, hδ, hbound⟩ := h
  have hd' := hδ.comp (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected f z)
  refine ⟨Nat.card Q * ℓ ^ d, Nat.mul_pos Nat.card_pos (pow_pos hℓ.pos d),
    nsmul_eq_zero_of_frobenius_fibre (f ≫ r) hd ht θ hθ (δ.comp (fundamentalGroupHom f z))
      hd' c (ℓ ^ d) ?_⟩
  intro E _ _ t γ hγ hc
  obtain ⟨Y, _, q, _, _, _, i, u, _, χ, a, hi, hu, _, _, hχ, hv, _, he⟩ :=
    exists_fibre_character r f s hs ht θ hθ hσ t
  obtain ⟨m, hm⟩ := uniform_primary_order (ℓ := ℓ) χ (by
    intro g
    obtain ⟨y, hy⟩ := hv g
    rw [hy]
    exact hp y)
  have h1 := (hbound (Multiplicative T)).arithmetic (L := AlgebraicClosure E)
    (t ≫ f) _ (hγ.map f) (hc ▸ IsConj.refl _) q i hi u hu χ hχ m hm a
  rw [← he, ← toAdd_pow, h1]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
