/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusInvariant
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Uniform bounds for invariant primary characters of a geometric curve -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve

namespace HigherDimensionalClassFieldTheory.Curves

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    (q : X ⟶ Spec (.of k)) [IsProper q] [SmoothOfRelativeDimension 1 q]
    [GeometricallyConnected q] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Limits.pullback (ξ k L) q)

local notation "C" => TopologicalAbelianization π₁ᵉᵗ(y)

/-- At a smooth proper geometrically connected curve the primary
Frobenius-fixed characters have bounded order, including at the residue
characteristic. The bound is independent of the character and its target. -/
theorem exists_pow_bound_frobenius_invariant (ℓ : ℕ) [Fact ℓ.Prime] :
    let := Fintype.ofFinite k
    let := GeometricallyConnected.connectedSpace_of_subsingleton
      (Limits.pullback.fst (ξ k L) q)
    ∃ s : ℕ, ∀ {A : Type v} [CommGroup A] [TopologicalSpace A] [T2Space A] (χ : C →ₜ* A),
      (∀ a, χ a ^ (ℓ ^ (s + 1)) = 1) →
      (∀ a, χ (geometricAbelianGaloisAction k L X q y
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L) a) = χ a) →
      ∀ a, χ a ^ (ℓ ^ s) = 1 := by
  intro fin conn
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : GeometricallyIntegral q := Smooth.geometricallyIntegral_of_geometricallyConnected q
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsCurve k q := SmoothOfRelativeDimension.isCurve q
  let z := y ≫ Limits.pullback.snd (ξ k L) q
  have := (isClassFieldTheory q z).finite_ker
  let m := Nat.card (abelianArithmetic k (AlgebraicClosure k) q z).toMonoidHom.ker
  refine ⟨m, ?_⟩
  intro A _ _ _ χ hχ hf a
  exact pow_prime_eq_one_of_pow_eq_one (Fact.out : ℓ.Prime) Nat.card_pos
    (pow_card_ker_of_frobenius_invariant k L q y χ hf a) (hχ a)

end HigherDimensionalClassFieldTheory.Curves
