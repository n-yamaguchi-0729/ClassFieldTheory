/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.StrictImage
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeInertia
import Nyll.EtaleFundamentalGroups.Inertia.AbelianInertiaRoot
import Nyll.SchemeTheory.Morphisms.ArithmeticResidueRoots
import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters

/-! # Uniform bounds for abelian inertia at horizontal divisors -/

public section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.CartierBoundary
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport)
    [ConnectedSpace D.val.supportComplement] (E : Component D)
    [CharZero (X.residueField (componentPoint D E))]

include p in
/-- The strict generic image in every discrete abelian representation
has order bounded solely in terms of the residue field of the component. -/
theorem exists_strictInertia_card_bound
    {Ξ : Type u} [Field Ξ] [IsSepClosed Ξ]
    (xi : Spec (.of Ξ) ⟶ Spec (.of (boundaryStrictFractionField D E))) :
    ∃ N : ℕ, ∀ (A : Type v) [CommGroup A] [TopologicalSpace A]
      [DiscreteTopology A] [Finite A]
      (χ : π₁ᵉᵗ(xi ≫ boundaryStrictGenericMorphism D hreg E) →ₜ* A),
      Nat.card (χ.toMonoidHom.comp (fundamentalGroupHom
        (boundaryStrictGenericMorphism D hreg E) xi).toMonoidHom).range ≤ N := by
  obtain ⟨N, hN⟩ := p.arithmetic_residue_root_bound (componentPoint D E)
  refine ⟨N, ?_⟩
  intro A _ _ _ _ χ
  let j := boundaryStrictGenericMorphism D hreg E
  obtain ⟨W, hW, w, e, he, heq⟩ :=
    exists_galoisObject_discreteCharacter_embedding (fiber (xi ≫ j)) χ
  have : Finite (Aut W)ᵐᵒᵖ := Finite.of_injective e he
  obtain ⟨z, hz, hi⟩ :=
    exists_componentNormalizationPoint_strictImage_le_inertia D hreg E xi W hW w
  let q := finiteEtaleGaloisCoverQuotientOfMorphism j xi W hW w
  rw [← heq]
  change Nat.card (e.comp q).range ≤ N
  rw [MonoidHom.range_comp, Subgroup.card_map_of_injective he]
  refine (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hi)).trans ?_
  refine finiteCoverInertia_card_le D hreg W hW E z hz N ?_
  intro R _ _ K L _ _ _ _ _ _ _ _ _ Q _ _ μ hμ hA
  have hc (σ τ : Gal(L/K)) : σ * τ = τ * σ := by
    apply hμ
    apply he
    rw [map_mul, map_mul, map_mul, map_mul, mul_comm]
  have : CharZero (IsLocalRing.ResidueField R) :=
    inferInstanceAs (CharZero (X.residueField (componentPoint D E)))
  exact le_of_not_gt fun h ↦ hN _ h (exists_primitiveRoot_of_abelian_galois_inertia Q hc)

end EtaleFundamentalGroups.CartierBoundary
