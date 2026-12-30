/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointExtension

/-! # Field-source Galois actions for possibly inseparable maps -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {F L Ω Λ : Type u} [Field F] [Field L] [Algebra F L]
    [Field Ω] [Field Λ] [Algebra F Ω] [Algebra L Λ]
    [IsSepClosure F Ω] [IsSepClosure L Λ] [IsSepClosed Ω] [IsSepClosed Λ]

/-- The two separable closures need not coincide. We choose one embedding,
then restrict every automorphism along that same embedding. -/
theorem exists_compatible_embedding (F L Ω Λ : Type u) [Field F] [Field L] [Algebra F L]
    [Field Ω] [Field Λ] [Algebra F Ω] [Algebra L Λ]
    [IsSepClosure F Ω] [IsSepClosed Λ] :
    ∃ e : Ω →+* Λ, (∀ a, e (algebraMap F Ω a) = algebraMap L Λ (algebraMap F L a)) ∧
      ∀ σ : Gal(Λ/L), ∃ τ : Gal(Ω/F), ∀ a, e (τ a) = σ (e a) := by
  let : Algebra F Λ := ((algebraMap L Λ).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L Λ := IsScalarTower.of_algebraMap_eq' rfl
  let e : Ω →ₐ[F] Λ := IsSepClosed.lift (K := F) (L := Ω) (M := Λ)
  let : Algebra Ω Λ := e.toAlgebra
  have : IsScalarTower F Ω Λ := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  refine ⟨e.toRingHom, e.commutes, fun σ => ⟨(σ.restrictScalars F).restrictNormal Ω, ?_⟩⟩
  exact fun a => (σ.restrictScalars F).restrictNormal_commutes Ω a

/-- One change of geometric point intertwines the actions for all pairs of
automorphisms compatible with the given embedding. -/
theorem fieldSourceAbsoluteGaloisHom_embedding
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (i : Y ⟶ X)
    (p : Spec (.of F) ⟶ X) (q : Spec (.of L) ⟶ Y)
    (hi : q ≫ i = Spec.algebraMap F L ≫ p)
    (e : Ω →+* Λ) (he : ∀ a, e (algebraMap F Ω a) = algebraMap L Λ (algebraMap F L a)) :
    ∃ s : fiber ((ξ L Λ ≫ q) ≫ i) ≅ fiber (ξ F Ω ≫ p),
      ∀ (σ : Gal(Λ/L)) (τ : Gal(Ω/F)), (∀ a, e (τ a) = σ (e a)) →
        s.conjAut (fundamentalGroupHom i (ξ L Λ ≫ q) (fieldSourceAbsoluteGaloisHom L Λ q σ)) =
          fieldSourceAbsoluteGaloisHom F Ω p τ := by
  let m := Spec.map (CommRingCat.ofHom e)
  have hp : m ≫ ξ F Ω ≫ p = (ξ L Λ ≫ q) ≫ i := by
    rw [Category.assoc, hi, ← Category.assoc, ← Category.assoc]
    unfold m
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext he)
  refine ⟨(extendFiberIso _ _ m hp).symm, ?_⟩
  intro σ τ h
  have hL := fundamentalGroupHom_point_of_point_action
    q (ξ L Λ) (suppliedGaloisEquivFundamentalGroup L Λ σ)
    σ.toRingHom (suppliedGaloisEquivFundamentalGroup_point L Λ σ)
  have hf := fundamentalGroupHom_point_of_point_action
    i (ξ L Λ ≫ q) (fieldSourceAbsoluteGaloisHom L Λ q σ) σ.toRingHom hL
  have hF := fundamentalGroupHom_point_of_point_action
    p (ξ F Ω) (suppliedGaloisEquivFundamentalGroup F Ω τ)
    τ.toRingHom (suppliedGaloisEquivFundamentalGroup_point F Ω τ)
  refine conjAut_extendFiberIso _ _ m hp _ _ _ _ hF hf ?_
  unfold m
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext h)

end AlgebraicGeometry.FiniteEtale
