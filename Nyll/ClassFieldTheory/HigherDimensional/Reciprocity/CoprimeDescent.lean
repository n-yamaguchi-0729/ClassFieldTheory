/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.ChowExtension
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.CoprimeExtensions
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.CoprimeInjectivity

/-! # Descent of unramified class field theory over finite fields -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (x : Spec (.of Ω) ⟶ X)

/-- Unramified class field theory descends from two finite extensions of
coprime degrees. The three assertions descend independently. -/
theorem IsClassFieldTheory.of_coprime_extensions
    (K L : Type u) [Field K] [Field L] [Finite K] [Finite L] [Algebra k K] [Algebra k L]
    [IsIntegral (Limits.pullback p (ξ k K))] [IsIntegral (Limits.pullback p (ξ k L))]
    {A B : Type u} [Field A] [Field B] [IsSepClosed A] [IsSepClosed B]
    (y : Spec (.of A) ⟶ Limits.pullback p (ξ k K))
    (z : Spec (.of B) ⟶ Limits.pullback p (ξ k L))
    (hc : Nat.Coprime (Module.finrank k K) (Module.finrank k L))
    (hK : IsClassFieldTheory (Limits.pullback.snd p (ξ k K)) y)
    (hL : IsClassFieldTheory (Limits.pullback.snd p (ξ k L)) z) :
    IsClassFieldTheory p x where
  finite := ChowZero.finite_degree_ker_of_coprime_extensions p K L hc hK.finite hL.finite
  injective := injective_reciprocity_of_coprime_extensions p x K L y z hc hK.injective hL.injective
  dense := denseRange_reciprocity_of_coprime_extensions p x K L y z hc hK.dense hL.dense

end HigherDimensionalClassFieldTheory
