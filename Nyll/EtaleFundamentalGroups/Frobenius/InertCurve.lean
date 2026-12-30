/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.FiniteQuotient
public import Nyll.EtaleFundamentalGroups.Frobenius.Projective
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedCurve

/-! # Testing finite quotients on one smooth curve

The curve may be defined after an extension of constants. All marked
points lift with a common degree prime to the prescribed modulus and
the quotient order. Surjectivity is independent of the chosen path.
-/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    (hp : IsProjectiveMorphism p) (hd : 0 < topologicalKrullDim X)
    {z : Spec (.of Ω) ⟶ X} {G : Type v} [Group G] [TopologicalSpace G]
    [Finite G] [DiscreteTopology G] (δ : π₁ᵉᵗ(z) →ₜ* G)

include hp hd in
/-- A single smooth integral curve detects an arbitrary finite quotient
of the full fundamental group, with finitely many extra marked points. -/
theorem exists_inert_curve_of_finite_quotient (hs : Function.Surjective δ)
    {S : Set X} (hS : S.Finite) (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (C : Scheme.{u}) (i : C ⟶ X) (_ : IsIntegral C),
      0 < n ∧ Nat.Coprime n m ∧ topologicalKrullDim C = 1 ∧ IsFinite i ∧
      SmoothOfRelativeDimension 1 (i ≫ p) ∧ i.LiftsFiniteFieldPoints S n ∧
      ∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C)
        (s : fiber (w ≫ i) ≅ fiber z), Function.Surjective (pullbackQuotient δ i w s) := by
  obtain ⟨A, hA, hrep⟩ := exists_finite_frobenius_representatives δ
    (dense_fieldFrobeniusElements_projective p hp z) hs
  obtain ⟨n, C, i, hn, hc, hC, hdC, hi, hsm, hl⟩ :=
    exists_finite_smooth_curve_lifting p hp hd (hS.union hA) (m * Nat.card G)
      (Nat.mul_pos hm Nat.card_pos)
  obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
  refine ⟨n, C, i, hC, hn, hc₁, hdC, hi, hsm, ?_, ?_⟩
  · intro E _ _ x hx
    exact hl x (hx.trans Set.subset_union_left)
  · intro L _ _ w s
    apply hrep.surjective hc₂ _ w s
    intro E _ _ x hx
    exact hl x (hx.trans Set.subset_union_right)

end AlgebraicGeometry.FiniteEtale
