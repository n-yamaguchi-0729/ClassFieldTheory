/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.LineOrder
public import StacksFrontier.AlgebraicGeometry.Curves.RationalMapExtension
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Maps from the polynomial charts of a function field to a proper model -/

public section

open CategoryTheory Algebra.CurveCovers Polynomial

open scoped nonZeroDivisors

namespace AlgebraicGeometry

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{u}}

/-- A point of a proper variety over the function field of a normal curve
extends over that curve, with the specified generic restriction. -/
theorem extend_from_generic_curve (p : X ⟶ Spec (.of k)) [IsCurve k p] [IsNormal X]
    [IsIntegral X] (q : Y ⟶ Spec (.of k)) [IsProperVariety k q]
    (j : Spec X.functionField ⟶ Y)
    (hj : j ≫ q = X.fromSpecStalk (genericPoint X) ≫ p) :
    ∃ f : X ⟶ Y, f ≫ q = p ∧ X.fromSpecStalk (genericPoint X) ≫ f = j := by
  have : IsCurve k (Over.mk p).hom := inferInstanceAs (IsCurve k p)
  have : IsIntegral (Over.mk p).left := inferInstanceAs (IsIntegral X)
  have : IsNormal (Over.mk p).left := inferInstanceAs (IsNormal X)
  have : IsProperVariety k (Over.mk q).hom := inferInstanceAs (IsProperVariety k q)
  obtain ⟨g, hg⟩ := (toRationalMap_bijective k (Over.mk p) (Over.mk q)).surjective
    (Scheme.RationalMap.equivFunctionFieldOver p q ⟨j, hj⟩)
  have hr : g.left.toRationalMap = Scheme.RationalMap.ofFunctionField p q j hj :=
    congrArg Subtype.val hg
  refine ⟨g.left, Over.w g, ?_⟩
  have he := congrArg Scheme.RationalMap.fromFunctionField hr
  rw [Scheme.RationalMap.fromFunctionField_ofFunctionField] at he
  exact (Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap g.left (genericPoint X)).symm.trans he

/-- The spectrum of a normal polynomial order is a curve. -/
theorem isCurve_lineOrder (O : LineOrder k K) :
    IsCurve k (Spec.map (CommRingCat.ofHom (algebraMap k O.A))) := by
  have h : Algebra.FiniteType k O.A :=
    Algebra.FiniteType.trans (show Algebra.FiniteType k k[X] from inferInstance) inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k O.A))) :=
    HasRingHomProperty.Spec_iff.mpr
      (show (algebraMap k O.A).FiniteType from RingHom.finiteType_algebraMap.mpr h)
  refine { toIsVariety := { toIsIntegral := inferInstance }, topologicalKrullDim_eq_one := ?_ }
  change topologicalKrullDim (PrimeSpectrum O.A) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← Algebra.IsIntegral.ringKrullDim_eq k[X] O.A,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- A generic map into a proper variety extends to every normal polynomial order. -/
theorem extend_from_lineOrder (O : LineOrder k K)
    (q : Y ⟶ Spec (.of k)) [IsProperVariety k q] (j : Spec (.of K) ⟶ Y)
    (hj : j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ f : Spec (.of O.A) ⟶ Y,
      Spec.map (CommRingCat.ofHom (algebraMap O.A K)) ≫ f = j := by
  let A := CommRingCat.of O.A
  have : IsDomain A := inferInstanceAs (IsDomain O.A)
  let p := Spec.map (CommRingCat.ofHom (algebraMap k O.A))
  have : IsNormal (Spec A) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed O.A)
  have : IsCurve k p := isCurve_lineOrder O
  let : Algebra O.A (Spec A).functionField := instAlgebraCarrierFunctionFieldSpec A
  have : IsFractionRing O.A (Spec A).functionField :=
    functionField_isFractionRing_of_affine A
  let e : K ≃ₐ[O.A] (Spec A).functionField :=
    IsLocalization.algEquiv O.A⁰ K (Spec A).functionField
  let i := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  let d := Spec.map (CommRingCat.ofHom (algebraMap O.A K))
  have he : i ≫ d = (Spec A).fromSpecStalk (genericPoint (Spec A)) := by
    rw [Spec.fromSpecStalk_eq']
    dsimp only [i, d]
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ e.commutes a)
  have hp : d ≫ p = j ≫ q := by
    dsimp only [d, p]
    rw [hj, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k O.A K).symm
  obtain ⟨f, _, hf⟩ := extend_from_generic_curve p q (i ≫ j)
    (by rw [← he, Category.assoc, Category.assoc, hp])
  refine ⟨f, (cancel_epi i).mp ?_⟩
  rw [← Category.assoc, he, hf]

end AlgebraicGeometry
