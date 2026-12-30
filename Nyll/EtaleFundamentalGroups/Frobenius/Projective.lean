/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.CoprimeDensity
public import Nyll.EtaleFundamentalGroups.Frobenius.OpenCurve
import Nyll.EtaleFundamentalGroups.GeometricFiber.ProjectiveLine
import Nyll.EtaleFundamentalGroups.GeometricFiber.ConnectedPullbacks
import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient
import Nyll.SchemeTheory.ProjectiveSpace.Bertini.ProjectiveSection
import Nyll.SchemeTheory.LocalGeometry.FiniteDimension
import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralPoint
import Nyll.SchemeTheory.Morphisms.ProjectiveConstants
import Nyll.SchemeTheory.Normalization.FiniteSeparable
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Frobenius density on smooth projective varieties over finite fields

Apply Bertini with a degree constraint for each finite quotient separately.
This gives density in the full fundamental group, before abelianization.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry.ProjSpace AlgebraicCurve

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)

private def DenseInDimension (d : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] {T : Scheme.{u}} [IsIntegral T]
    (t : T ⟶ Spec (.of F)) [IsProper t] [Smooth t] [GeometricallyIntegral t],
    IsProjectiveMorphism t → topologicalKrullDim T = (d : WithBot ℕ∞) →
    ∀ {A : Type u} [Field A] [IsSepClosed A] (x : Spec (.of A) ⟶ T),
      Dense (fieldFrobeniusElements x)

private theorem denseInDimension (d : ℕ) : DenseInDimension.{u} d := by
  induction d with
  | zero =>
    intro F _ _ T _ t _ _ _ _ hd A _ _ x
    rw [Nat.cast_zero] at hd
    have := GeometricallyIntegral.isIso_of_topologicalKrullDim_le_zero t hd.le
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) F)
    let y := P.genericExtensionMorphism (AlgebraicClosure P.functionField)
    have := projectiveLine_smoothOfRelativeDimension F
    have h := dense_fieldFrobeniusElements_of_surjective (π F 1) y
      (fundamentalGroupHom_bijective_projectiveLine F y).2
      (dense_fieldFrobeniusElements_curve (π F 1) y) (x ≫ t)
    exact dense_fieldFrobeniusElements_of_surjective (inv t) (x ≫ t)
      (fundamentalGroupHom_bijective_of_pullback_isEquivalence (inv t) _).2 h x
  | succ d ih =>
    intro F _ _ T _ t _ _ _ ht hd A _ _ x
    cases d with
    | zero =>
      rw [Nat.cast_one] at hd
      have : IsCurve F t := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := hd }
      have := smoothOfRelativeDimension_one_of_isCurve F t
      exact dense_fieldFrobeniusElements_curve t x
    | succ d =>
      apply dense_fieldFrobeniusElements_of_coprime_covers
      intro m hm
      obtain ⟨K, _, _, _, hc, Y, j, _, _, _, hpr, he, hconn⟩ :=
        exists_smooth_section_coprime t ht hd m hm
      let S := Limits.pullback t (ξ F K)
      let f := Limits.pullback.fst t (ξ F K)
      let q := j ≫ Limits.pullback.snd t (ξ F K)
      have hS : IsIntegral S :=
        GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback t (ξ F K))
      have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
      have : IsProper q := isProper_of_isProjectiveMorphism q hpr
      have : Module.Finite F K := .of_finite
      let w := S.genericExtensionMorphism (AlgebraicClosure S.functionField)
      let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
      have hf (a : T) : f.finrank a = Module.finrank F K := by
        rw [Scheme.Hom.finrank_pullback_fst]
        exact (Scheme.Hom.finrank_SpecMap_algebraMap F K _).trans
          (by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl)
      refine ⟨S, hS, f, inferInstance, _, inferInstance, inferInstance, w, ?_, ?_⟩
      · rwa [hf]
      · exact dense_fieldFrobeniusElements_of_surjective j y
          (fundamentalGroupHom_surjective_of_connected_pullbacks j hconn y) (ih q hpr he y) w

include hp in
/-- The Frobenius elements of finite-field valued points are dense in
the étale fundamental group of a smooth projective integral scheme over
a finite field. No fixed field of constants or choice of path is needed. -/
theorem dense_fieldFrobeniusElements_projective : Dense (fieldFrobeniusElements z) := by
  obtain ⟨K, _, _, _, q, _, _, hq, _⟩ := hp.exists_geometricallyIntegral_constants
  have : Finite K := Module.finite_of_finite k
  have := isProper_of_isProjectiveMorphism q hq
  obtain ⟨d, hd⟩ := exists_nat_topologicalKrullDim q
  exact denseInDimension d q hq hd z

end AlgebraicGeometry.FiniteEtale
