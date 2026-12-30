/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.ConstantNorm
public import Nyll.ClassFieldTheory.HigherDimensional.SurfacePush

/-! # Generating all degree-zero classes on the original variety from one surface -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

/-- A single smooth projective surface finite over the given variety
generates its entire degree-zero Chow group over the original field.
The image on the full Chow group is described by a divisibility condition,
and the surface can be required to meet any prescribed finite set of points. -/
theorem exists_surface_intrinsicPushZero_surjective_coprime_through
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : 2 ≤ topologicalKrullDim X)
    {S : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X))
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of K)) (_ : IsProper q)
        (i : Y ⟶ X) (_ : IsFinite i) (h : i ≫ p = q ≫ ξ k K),
        Smooth q ∧ GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim Y = 2 ∧ S ⊆ Set.range i ∧
        Function.Surjective (ChowZero.intrinsicPushZero q p i h) ∧
        ∀ a : ChowZero p, a ∈ (ChowZero.intrinsicPush q p i).range ↔
          (Module.finrank k K : ℤ) ∣ ChowZero.degree p a := by
  obtain ⟨K, fld, fin, alg, hK, T, r, t, ht, hpb, Y, j, hj, hs, hg, hpr, he, hr, hb, -⟩ :=
    exists_surface_push_bijective_coprime_through p hp hd hS hc m hm
  have := ZeroCycle.finite_specMap (k := k) K
  have : Surjective (ξ k K) := ⟨Function.surjective_to_subsingleton _⟩
  have : IsFinite r := MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip inferInstance
  have : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have h : (j ≫ r) ≫ p = (j ≫ t) ≫ ξ k K := by rw [Category.assoc, hpb.w, Category.assoc]
  have hsurj : Function.Surjective (ChowZero.intrinsicPushZero (j ≫ t) p (j ≫ r) h) := by
    rw [ChowZero.intrinsicPushZero_comp_pushZero t p r hpb.w j]
    exact (intrinsicPushZero_surjective_of_isPullback p hp t r hpb).comp hb.2
  refine ⟨K, fld, fin, alg, hK, Y, j ≫ t, inferInstance, j ≫ r, inferInstance, h, hs, hg,
    hpr, he, ?_, hsurj, ?_⟩
  · intro x hx
    obtain ⟨u, hu⟩ := r.surjective x
    obtain ⟨z, hz⟩ := hr u (by rw [hu]; exact hx)
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, hu]⟩
  · have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ t)
    have := geometricallyConnected_of_geometricallyIrreducible (j ≫ t)
    let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
    exact ChowZero.mem_range_intrinsicPush_iff_dvd_degree (j ≫ t) p (j ≫ r) h hsurj
      (isClassFieldTheory (j ≫ t) hpr y).surjective_degree

end HigherDimensionalClassFieldTheory
