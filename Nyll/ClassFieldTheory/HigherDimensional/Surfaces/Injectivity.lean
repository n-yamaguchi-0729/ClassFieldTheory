/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.ExtensionObstruction
public import Nyll.ClassFieldTheory.HigherDimensional.Density.Projective
public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.TwoPencils

/-! # Injectivity of unramified reciprocity on smooth projective surfaces -/

public section

universe u

open CategoryTheory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

/-- A nonzero class in the kernel would be detected by a primary character
vanishing at a closed point of degree prime to the same prime. Two pencils
realize this character over a tower of extensions of prime-to-ℓ degree.
Transfer back down the tower contradicts the exact order of its value. -/
theorem injective_reciprocity_of_dim_two
    {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    [GeometricallyIntegral p] (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)
    (hd : topologicalKrullDim X = 2) : Function.Injective (reciprocity p z) := by
  apply (injective_iff_map_eq_zero (reciprocity p z)).mpr
  intro a ha
  by_contra hne
  have := geometricallyConnected_of_geometricallyIrreducible p
  obtain ⟨ℓ, hℓ, x, hx, χ, hχ, hχx, hobs⟩ :=
    exists_primary_character_obstruction p z (hasReciprocityImage p hp z).surjective_degree a ha hne
  obtain ⟨K, _, _, _, hK, P, _, q, _, r, _, hr, L, _, _, _, hL, Q, _, t, _, s, _,
    hs, A, _, _, w, ψ, hψ⟩ := Surfaces.exists_extension_character p hp hd x hℓ hx χ hχ hχx
  let : Algebra k L := Algebra.compHom L (algebraMap k K)
  have : IsScalarTower k K L := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite k K := .of_finite
  have : Module.Finite K L := .of_finite
  have hc : Nat.Coprime (Module.finrank k L) ℓ := by
    rw [← Module.finrank_mul_finrank k K L]
    exact Nat.Coprime.mul_left hK hL
  have hf : IsPullback (s ≫ r) t p (ξ k L) := by
    have he : ξ K L ≫ ξ k K = ξ k L := by
      rw [← Spec.map_comp]
      rfl
    rw [← he]
    exact hs.paste_horiz hr
  obtain ⟨b, hb, hχb⟩ := hobs hc t (s ≫ r) hf w
  have hz : χ (ChowZero.intrinsicPush t p (s ≫ r) b) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← hψ, AddMonoidHom.comp_apply, hb, map_zero]
  exact hℓ.ne_one (hχb.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr hz))

end HigherDimensionalClassFieldTheory
