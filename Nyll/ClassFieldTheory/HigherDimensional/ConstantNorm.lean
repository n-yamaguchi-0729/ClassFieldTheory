/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.ChowExtension
public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicDegree
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Functoriality
public import Nyll.ClassFieldTheory.HigherDimensional.Projective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmeticKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricConstantRange
import Nyll.SchemeTheory.Morphisms.ProjectivePullback

/-! # Norms of zero-cycle classes under constant field extension -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

attribute [local instance] geometricallyConnected_of_geometricallyIrreducible

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p)

include hp

/-- The norm from any finite extension of the field of constants is
surjective on degree-zero Chow groups. No condition on the extension
degree or on the characteristic is required. -/
theorem intrinsicPushZero_surjective_of_isPullback
    {K : Type u} [Field K] [Finite K] [Algebra k K] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of K)) [IsProper q] (f : Y ⟶ X) [IsProper f]
    (h : IsPullback f q p (ξ k K)) :
    Function.Surjective (ChowZero.intrinsicPushZero q p f h.w) := by
  have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) h inferInstance
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  have hx := isClassFieldTheory p hp x
  have hy := isClassFieldTheory q (hp.of_isPullback h) y
  intro a
  let c := hx.degreeZeroEquiv (Multiplicative.ofAdd a)
  obtain ⟨g, hg⟩ := abelianArithmetic_ker_le_range_of_isPullback p x q y f h c.property
  have hk : abelianArithmetic K (AlgebraicClosure K) q y g = 1 := by
    apply (abelianArithmetic_map_eq_one_iff p x q y f h.w g).mp
    exact (congrArg (abelianArithmetic k (AlgebraicClosure k) p x) hg).trans c.property
  obtain ⟨b, hb⟩ := hy.degreeZeroEquiv.surjective ⟨g, hk⟩
  have hb' : (reciprocity q y b.toAdd.val).toMul = g := congrArg Subtype.val hb
  refine ⟨b.toAdd, Subtype.ext (hx.injective (Additive.toMul.injective ?_))⟩
  change (reciprocity p x (ChowZero.intrinsicPush q p f b.toAdd.val)).toMul = c.val
  rw [← reciprocity_intrinsicPush p x q y f, hb']
  exact hg

/-- The image of the norm on the full Chow group consists exactly of
classes whose degree is divisible by the extension degree. -/
theorem mem_range_pushExtension_iff_dvd_degree
    (K : Type u) [Field K] [Finite K] [Algebra k K] (a : ChowZero p) :
    a ∈ (ChowZero.pushExtension p K).range ↔
      (Module.finrank k K : ℤ) ∣ ChowZero.degree p a := by
  have := ZeroCycle.finite_specMap (k := k) K
  let q := Limits.pullback.snd p (ξ k K)
  let f := Limits.pullback.fst p (ξ k K)
  have : IsIntegral (Limits.pullback p (ξ k K)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton q
  let y := (Limits.pullback p (ξ k K)).genericExtensionMorphism
    (AlgebraicClosure (Limits.pullback p (ξ k K)).functionField)
  exact ChowZero.mem_range_intrinsicPush_iff_dvd_degree q p f Limits.pullback.condition
    (intrinsicPushZero_surjective_of_isPullback p hp q f (.of_hasPullback _ _))
    (isClassFieldTheory q (hp.baseChange (ξ k K)) y).surjective_degree a

end HigherDimensionalClassFieldTheory
