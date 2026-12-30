/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Nyll.SchemeTheory.Affine.GeometricallyConnectedOfGlobalSections
import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.CancelEtale

/-! # Smooth integral projective schemes over their full field of constants -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Over a perfect field the same smooth integral projective scheme is
geometrically integral over a finite extension of the ground field.
The new base field is the field of global functions. -/
theorem IsProjectiveMorphism.exists_geometricallyIntegral_constants
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] (hp : IsProjectiveMorphism p) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (q : X ⟶ Spec (.of K)), q ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ∧
        Smooth q ∧ IsProjectiveMorphism q ∧ GeometricallyIntegral q := by
  have := isProper_of_isProjectiveMorphism p hp
  let K : Type u := Γ(X, ⊤)
  let : Field K := (isField_of_universallyClosed k p).toField
  let u : k →+* K := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  let : Algebra k K := u.toAlgebra
  have hf : u.Finite := (finite_appTop_of_universallyClosed k p).comp
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of k)).inv).2)
  have : Module.Finite k K := hf
  let q : X ⟶ Spec (.of K) := X.toSpecΓ
  let j := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hj : IsFiniteEtale j := by
    unfold j
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteEtale_algebraMap_iff]
    exact ⟨⟨Algebra.FormallyEtale.of_isSeparable k K,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩, inferInstance⟩
  have he : q ≫ j = p := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) = p
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hq : IsProjectiveMorphism q := IsProjectiveMorphism.of_comp q j (he.symm ▸ hp)
  have := isProper_of_isProjectiveMorphism q hq
  have : Smooth (q ≫ j) := he.symm ▸ ‹Smooth p›
  have hs := Smooth.of_comp_of_etale q j
  have : IsIso q.appTop := by
    change IsIso X.toSpecΓ.appTop
    rw [Scheme.toSpecΓ_appTop]
    infer_instance
  have := geometricallyConnected_of_isIso_appTop_to_field q
  exact ⟨K, inferInstance, inferInstance, inferInstance, q, he, hs, hq,
    Smooth.geometricallyIntegral_of_geometricallyConnected q⟩

end AlgebraicGeometry
