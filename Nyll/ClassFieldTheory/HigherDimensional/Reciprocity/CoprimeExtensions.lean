/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.CoverDegree
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Descent of Frobenius density through extensions of constants -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (x : Spec (.of Ω) ⟶ X)

local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p x)

/-- Density after one finite extension of constants bounds the index of the
closed reciprocity image over the original field. Only the indicated base
change needs to be integral. -/
theorem reciprocity_index_dvd_extension (K : Type u) [Field K] [Finite K] [Algebra k K]
    [IsIntegral (Limits.pullback p (ξ k K))]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ Limits.pullback p (ξ k K))
    (hd : DenseRange (reciprocity (Limits.pullback.snd p (ξ k K)) y).toMultiplicativeLeft) :
    (ρ).range.topologicalClosure.index ∣ Module.finrank k K := by
  have : Module.Finite k K := .of_finite
  let f := Limits.pullback.fst p (ξ k K)
  have h := reciprocity_index_dvd_finrank p x (Limits.pullback.snd p (ξ k K)) y f hd
  have hf (a : X) : f.finrank a = Module.finrank k K := by
    rw [Scheme.Hom.finrank_pullback_fst]
    exact (Scheme.Hom.finrank_SpecMap_algebraMap k K _).trans
      (by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl)
  rwa [hf] at h

/-- Density descends from two finite extensions of coprime degrees.
The geometric points over the three schemes can be chosen independently. -/
theorem denseRange_reciprocity_of_coprime_extensions
    (K L : Type u) [Field K] [Field L] [Finite K] [Finite L] [Algebra k K] [Algebra k L]
    [IsIntegral (Limits.pullback p (ξ k K))] [IsIntegral (Limits.pullback p (ξ k L))]
    {A B : Type u} [Field A] [Field B] [IsSepClosed A] [IsSepClosed B]
    (y : Spec (.of A) ⟶ Limits.pullback p (ξ k K))
    (z : Spec (.of B) ⟶ Limits.pullback p (ξ k L))
    (hc : Nat.Coprime (Module.finrank k K) (Module.finrank k L))
    (hK : DenseRange (reciprocity (Limits.pullback.snd p (ξ k K)) y).toMultiplicativeLeft)
    (hL : DenseRange (reciprocity (Limits.pullback.snd p (ξ k L)) z).toMultiplicativeLeft) :
    DenseRange ρ :=
  reciprocity_denseRange_of_index_dvd_coprime p x hc
    (reciprocity_index_dvd_extension p x K y hK) (reciprocity_index_dvd_extension p x L z hL)

end HigherDimensionalClassFieldTheory
