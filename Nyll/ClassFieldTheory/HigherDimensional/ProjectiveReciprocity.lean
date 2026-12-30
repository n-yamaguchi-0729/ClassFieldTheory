/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Projective
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Splitting

/-! # Projective class field theory in integral and profinite degrees -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [IsProper p]
    {z : Spec (.of Ω) ⟶ X}

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "C" => AbstractProfiniteCompletion (Multiplicative (ChowZero p))
local notation "η" => abstractProfiniteCompletionMapMonoidHom (Multiplicative (ChowZero p))

variable (p) [Smooth p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (z)

include hp

/-- **Kato–Saito reciprocity over a finite field.** The degree-zero Chow
group is finite and reciprocity is an isomorphism onto the arithmetic kernel
in degree zero. The integral pair is bijective in all degrees. On completion
one obtains a topological group isomorphism with the full abelianization. -/
theorem projective_reciprocity :
    Finite (ChowZero.degree p).ker ∧ Function.Surjective (ChowZero.degree p) ∧
      Function.Bijective (degreeZeroReciprocity p z) ∧
      Function.Bijective (arithmeticPair p z) ∧
      ∃ e : C ≃ₜ* G, ∀ a : ChowZero p,
        e (η (Multiplicative.ofAdd a)) = (reciprocity p z a).toMul := by
  have h := isClassFieldTheory p hp z
  have := geometricallyConnected_of_geometricallyIrreducible p
  exact ⟨h.finite, h.surjective_degree, h.degreeZeroEquiv.bijective,
    h.equiv.bijective, h.completionEquiv, h.completionEquiv_apply⟩

/-- All signed degree fibres are finite of the same cardinality. The formula
also covers varieties without a rational point. -/
theorem projective_degree_fibres (n : ℤ) :
    Finite {a : ChowZero p // ChowZero.degree p a = n} ∧
      Nat.card {a : ChowZero p // ChowZero.degree p a = n} =
        Nat.card (CommGroup.torsion G) := by
  have h := isClassFieldTheory p hp z
  have := geometricallyConnected_of_geometricallyIrreducible p
  have := h.finite
  obtain ⟨b, hb⟩ := h.surjective_degree 1
  exact ⟨Finite.of_equiv _ (ChowZero.degreeFiberEquiv hb n),
    Nat.card_congr (h.degreeFiberTorsionEquiv hb n)⟩

end HigherDimensionalClassFieldTheory
