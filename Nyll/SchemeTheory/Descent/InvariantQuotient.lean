/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.AffineAction
public import Nyll.SchemeTheory.RingTheory.FreePoint
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # The invariant spectrum as a finite étale quotient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

variable {G : Type*} [Group G] {S : Type u} [CommRing S] [MulSemiringAction G S]

local notation "A" => FixedPoints.subring S G
local notation "q" => Spec.algebraMap A S

theorem specAction_quotient (g : G) : specAction S g ≫ q = q := by
  unfold specAction Spec.algebraMap
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ r.property g)

/-- Descent of an invariant morphism to an affine scheme. -/
theorem exists_quotient_map {X : Scheme.{u}} [IsAffine X] (f : Spec (.of S) ⟶ X)
    (hf : ∀ g : G, specAction S g ≫ f = f) :
    ∃ i : Spec (.of A) ⟶ X, q ≫ i = f := by
  let j := Spec.preimage (f ≫ X.isoSpec.hom)
  have h (r : Γ(X, ⊤)) : j.hom r ∈ A := by
    intro g
    have e : j ≫ CommRingCat.ofHom (MulSemiringAction.toRingHom G S g) = j := by
      apply Spec.map_injective
      unfold j
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc]
      exact congrArg (· ≫ X.isoSpec.hom) (hf g)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) r
  let k := j.hom.codRestrict A h
  refine ⟨Spec.map (CommRingCat.ofHom k) ≫ X.isoSpec.inv, ?_⟩
  rw [← Category.assoc]
  have he : q ≫ Spec.map (CommRingCat.ofHom k) = f ≫ X.isoSpec.hom := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_preimage (f ≫ X.isoSpec.hom)]
    rfl
  rw [he, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem quotient_finite_etale [Finite G] [Algebra.FiniteType ℤ S]
    (h : MulSemiringAction.HasUnitDifferences G S) :
    IsFinite q ∧ Etale q := by
  have := MulSemiringAction.finite_over_invariants (R := S) G
  have := h.etale
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)⟩

end AlgebraicGeometry.SemilinearDescent
