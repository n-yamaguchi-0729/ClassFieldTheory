/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reduction.DimensionStep
public import Nyll.SchemeTheory.LocalGeometry.FiniteDimension

/-! # Representing arbitrary kernel classes on smooth projective surfaces -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    [GeometricallyIntegral p] (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)

include hp

/-- Every class killed by reciprocity is a pushforward of a class killed by
reciprocity on a smooth projective geometrically integral surface. The
surface is finite over the original variety. The extension of constants
can be chosen of degree prime to any given positive integer. -/
theorem exists_kernel_push_surface (hd : 2 ≤ topologicalKrullDim X)
    (a : ChowZero p) (ha : reciprocity p z a = 0) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of K)) (_ : IsProper q)
        (_ : Smooth q) (_ : GeometricallyIntegral q) (i : Y ⟶ X) (_ : IsFinite i),
        i ≫ p = q ≫ ξ k K ∧ IsProjectiveMorphism q ∧ topologicalKrullDim Y = 2 ∧
        ∃ (A : Type u) (_ : Field A) (_ : IsSepClosed A) (y : Spec (.of A) ⟶ Y)
          (b : ChowZero q), reciprocity q y b = 0 ∧ ChowZero.intrinsicPush q p i b = a := by
  obtain ⟨d, he⟩ := exists_nat_topologicalKrullDim p
  have h : 2 ≤ d := by
    rw [he] at hd
    exact_mod_cast hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at he
  clear hd h
  induction n generalizing k Ω X with
  | zero =>
    refine ⟨k, inferInstance, inferInstance, inferInstance, ?_, X, inferInstance, p,
      inferInstance, inferInstance, inferInstance, 𝟙 X, inferInstance, ?_, hp, ?_, Ω,
      inferInstance, inferInstance, z, a, ha, ?_⟩
    · rw [Module.finrank_self]
      exact Nat.coprime_one_left _
    · have he : ξ k k = 𝟙 _ := by
        exact Spec.map_id _
      rw [he, Category.comp_id, Category.id_comp]
    · simpa only [Nat.zero_add, Nat.cast_ofNat] using he
    · rw [ChowZero.intrinsicPush_id]
      rfl
  | succ d ih =>
    obtain ⟨L, fl, fin, alg, hl, Y, hi, q, hq, hs, hg, i, fi, h, hpr, he, A, fa, sa, y,
      b, hb, hb'⟩ := exists_kernel_push_of_dimension_succ p hp z he a ha m hm
    obtain ⟨K, fk, fin', alg', hk, Z, hi', r, hr, hs', hg', j, fj, h', hpr', he', B, fb,
      sb, w, c, hc, hc'⟩ := ih q hpr y b hb he
    let : Algebra k K := ((algebraMap L K).comp (algebraMap k L)).toAlgebra
    have : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite k L := .of_finite
    have : Module.Finite L K := .of_finite
    refine ⟨K, fk, fin', inferInstance, ?_, Z, hi', r, hr, hs', hg', j ≫ i, inferInstance,
      ?_, hpr', he', B, fb, sb, w, c, hc, ?_⟩
    · rw [← Module.finrank_mul_finrank k L K]
      exact Nat.coprime_mul_iff_left.mpr ⟨hl, hk⟩
    · have ht : ξ L K ≫ ξ k L = ξ k K := by
        rw [← Spec.map_comp]
        rfl
      rw [Category.assoc, h, ← Category.assoc, h', Category.assoc, ht]
    · rw [ChowZero.intrinsicPush_comp q p i, AddMonoidHom.comp_apply, hc', hb']

end HigherDimensionalClassFieldTheory
