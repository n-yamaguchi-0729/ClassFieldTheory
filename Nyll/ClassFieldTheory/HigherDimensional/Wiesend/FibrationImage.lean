/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenImage
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.InertCurve
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianFibreKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianOpenImage
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Open abelian image from a multisection of a smooth fibration -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral S]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)
    (j : Y ⟶ X) [Etale j] [QuasiCompact j]
    (r : S ⟶ Spec (.of k)) [Smooth r] [QuasiCompact r]
    (f : Y ⟶ S) [Smooth f]

local notation "π" => abelianFundamentalGroupHom

omit [Finite k] in
include r in
/-- An étale multisection already has open image on abelianizations when
the kernel of projection to the base is finite. -/
theorem exists_open_multisection {L K : Type u} [Field L] [IsSepClosed L]
    [Field K] [IsSepClosed K] (y : Spec (.of L) ⟶ Y) (b : Spec (.of K) ⟶ S)
    (hk : Finite (π y f b).toMonoidHom.ker) :
    ∃ (B : Scheme.{u}) (s : B ⟶ Y), IsIntegral B ∧ Etale (s ≫ f) ∧ QuasiCompact (s ≫ f) ∧
      ∀ {E : Type u} [Field E] [IsSepClosed E] (a : Spec (.of E) ⟶ B),
        IsOpen (Set.range (π a s y)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian r
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace r
  have : IsNoetherian S := ⟨⟩
  have := Smooth.isNormalIntegral_of_isIntegral r
  obtain ⟨U, _, B, v, s, _, _, _, _, he⟩ := exists_finiteEtale_multisection r f
  refine ⟨B, s, inferInstance, by rw [he]; infer_instance, by rw [he]; infer_instance, ?_⟩
  intro E _ _ a
  apply isOpen_abelian_range_of_finite_ker y a b s f hk
  rw [he]
  exact isOpen_abelian_range_etale a b (v ≫ U.ι)

/-- The form of the open-image curve used in Kerz–Schmidt 2.9. -/
@[expose] def HasOpenCurve : Prop :=
  ∃ (C : ClosedCurve p) (L : Type u) (_ : Field L) (_ : IsSepClosed L)
    (a : Spec (.of L) ⟶ C.normalized), IsOpen (Set.range (π a C.inclusion z))

theorem hasOpenCurve_of_finite_kernel [SmoothOfRelativeDimension 1 r]
    (he : f ≫ r = j ≫ p)
    (hk : ∀ {L K : Type u} [Field L] [IsSepClosed L] [Field K] [IsSepClosed K]
      (y : Spec (.of L) ⟶ Y) (b : Spec (.of K) ⟶ S),
        Finite (π y f b).toMonoidHom.ker) : HasOpenCurve p z := by
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  let b := y ≫ f
  obtain ⟨B, s, _, _, _, ho⟩ := exists_open_multisection r f y b (hk y b)
  let a := B.genericExtensionMorphism (AlgebraicClosure B.functionField)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  have := Smooth.isNormalIntegral_of_isIntegral p
  have h := isOpen_abelian_range_comp y a z s j (ho a) (isOpen_abelian_range_etale y z j)
  have hs : SmoothOfRelativeDimension 1 ((s ≫ f) ≫ r) :=
    smoothOfRelativeDimension_comp 0 1 _ r
  have := Smooth.isNormalIntegral_of_isIntegral ((s ≫ f) ≫ r)
  have := IsNormalIntegral.isNormal B
  have hd : topologicalKrullDim B = 1 := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension
      ((s ≫ f) ≫ r) 1
  have := LocallyQuasiFinite.of_comp s f
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace ((s ≫ f) ≫ r)
  have := LocallyOfFiniteType.isLocallyNoetherian ((s ≫ f) ≫ r)
  have : IsNoetherian B := ⟨⟩
  have : LocallyOfFiniteType (s ≫ j) := by
    have : LocallyOfFiniteType ((s ≫ j) ≫ p) := by
      rw [Category.assoc, ← he, ← Category.assoc]
      infer_instance
    exact LocallyOfFiniteType.of_comp this
  obtain ⟨C, i, hi⟩ := exists_normalized_closure p (s ≫ j) hd
  refine ⟨C, _, inferInstance, inferInstance, a ≫ i, ?_⟩
  apply isOpen_abelian_range_of_comp (a ≫ i) a z i C.inclusion
  rwa [hi]

variable {p z}

theorem HasOpenCurve.exact (h : HasOpenCurve p z) :
    Function.Surjective (reciprocityZero p z) ∧
      Function.Exact (reciprocity p z) (degreeObstruction p z) := by
  obtain ⟨C, L, _, _, a, ho⟩ := h
  exact exact_of_finite C.base a C.inclusion C.inclusion_base ho
    (curve_geometricSequence C.base a).exact

theorem HasOpenCurve.componentSequence (h : HasOpenCurve p z) (he : OpenCorrespondence p z) :
    ComponentSequence p z := by
  obtain ⟨C, L, _, _, a, ho⟩ := h
  exact he.of_curve C.base a C.inclusion C.inclusion_base ho

end HigherDimensionalClassFieldTheory.Wiesend
