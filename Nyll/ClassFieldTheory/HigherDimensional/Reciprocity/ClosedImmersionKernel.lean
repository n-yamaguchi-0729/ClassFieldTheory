/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.KernelLifting

/-! # Testing a reciprocity kernel class on a closed subscheme -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k L Ω Ω' : Type u} [Field k] [Finite k] [Field L] [Finite L]
    [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (p : X ⟶ Spec (.of k)) [IsProper p] (x : Spec (.of Ω) ⟶ X)

/-- A cycle supported on a closed subscheme can be tested there when both
reciprocity on the subscheme and the map on abelianized fundamental groups
are injective. -/
theorem classOf_eq_zero_of_closedImmersion
    (j : Z ⟶ X) [IsClosedImmersion j] (r : Z ⟶ Spec (.of L)) [IsProper r]
    (z : Spec (.of Ω') ⟶ Z) (hπ : Function.Injective (abelianFundamentalGroupHom z j x))
    (hi : Function.Injective (reciprocity r z))
    (a : ZeroCycle X) (hs : ∀ u ∈ a.support, u.val ∈ Set.range j)
    (ha : artin p x a = 0) : ChowZero.classOf p a = 0 := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨b, hb, he⟩ := exists_kernel_push_of_closedImmersion p x j r z hπ a hs ha
  rw [← he]
  exact ChowZero.classOf_push_eq_zero r p j b (hi (by rw [reciprocity_classOf, hb, map_zero]))

/-- After a finite extension of constants it suffices to find a closed
subscheme containing all points above the given support. No injectivity
assumption on the ambient scheme over the extension is needed. -/
theorem sq_finrank_smul_classOf_eq_zero_of_closedImmersion
    (K : Type u) [Field K] [Finite K] [Algebra k K] [IsIntegral (Limits.pullback p (ξ k K))]
    {E : Type u} [Field E] [IsSepClosed E]
    (y : Spec (.of E) ⟶ Limits.pullback p (ξ k K))
    (j : Z ⟶ Limits.pullback p (ξ k K)) [IsClosedImmersion j]
    (r : Z ⟶ Spec (.of L)) [IsProper r] (z : Spec (.of Ω') ⟶ Z)
    (hπ : Function.Injective (abelianFundamentalGroupHom z j y))
    (hi : Function.Injective (reciprocity r z)) (a : ZeroCycle X)
    (hs : ∀ u ∈ a.support, (Limits.pullback.fst p (ξ k K)) ⁻¹' {u.val} ⊆ Set.range j)
    (ha : reciprocity p x (ChowZero.classOf p a) = 0) :
    (Module.finrank k K) ^ 2 • ChowZero.classOf p a = 0 := by
  apply sq_finrank_smul_classOf_eq_zero_of_support p x K y a ha
  intro c hc h
  refine classOf_eq_zero_of_closedImmersion (Limits.pullback.snd p (ξ k K)) y
    j r z hπ hi c ?_ h
  intro v hv
  obtain ⟨u, hu, he⟩ := hc v hv
  exact hs u hu he

end HigherDimensionalClassFieldTheory
