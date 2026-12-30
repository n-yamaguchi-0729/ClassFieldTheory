/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.SimplyConnected
public import Nyll.EtaleFundamentalGroups.FiniteEtale.RationalCurve
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineRatFuncModel
public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveSpaceIntegral
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective

/-! # Arithmetic fundamental group of the projective line -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry.ProjSpace EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

/-- The projective line over any field has the same arithmetic fundamental
group as the field, including over imperfect fields. -/
theorem fundamentalGroupHom_bijective_projectiveLine (k : Type u) [Field k]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)) :
    Function.Bijective (fundamentalGroupHom (π k 1) x) := by
  let K := AlgebraicClosure k
  let T := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) (π k 1)
  let e : T ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) :=
    (isPullback_map k K 1).flip.isoPullback.symm
  have : IsIntegral T := IsIntegral.of_isIso e.inv
  let w := T.genericExtensionMorphism (AlgebraicClosure T.functionField)
  have hs : Subsingleton π₁ᵉᵗ(w ≫ e.hom) :=
    subsingleton_fundamentalGroup_ratFunc (projectiveLineRatFuncModel K) _
  have : Subsingleton π₁ᵉᵗ(w) :=
    (fundamentalGroupHom_bijective_of_pullback_isEquivalence e.hom w).1.subsingleton
  have : GeometricallyIntegral (π k 1) := projectiveSpace_geometricallyIntegral k 1
  have : GeometricallyConnected (π k 1) := by
    constructor
    intro F _ y Z fst snd h
    have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral _ _ _ h
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (π k 1)
  have := LocallyOfFiniteType.isLocallyNoetherian (π k 1)
  exact fundamentalGroupHom_bijective_of_subsingleton_geometric K (π k 1) w x

end AlgebraicGeometry.FiniteEtale
