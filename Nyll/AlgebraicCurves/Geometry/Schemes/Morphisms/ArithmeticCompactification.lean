/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.NormalizedChart
public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat
public import Nyll.SchemeTheory.Morphisms.RegularMultisection
public import Nyll.SchemeTheory.Morphisms.CompactifyMap
public import Nyll.SchemeTheory.Morphisms.GenericCurveDimension
public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import Nyll.AlgebraicCurves.Models.Construction.NormalCurve
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples

/-! # Compactifying a smooth curve family in mixed characteristic -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {S X : Scheme.{u}} [IsIntegral S] [IsIntegral X]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r]

include r in
omit [IsIntegral S] in
/-- Normalize a compactification without changing the given normal open.
Finiteness uses the Nagata property over the integer scheme. -/
theorem exists_normal_arithmetic_compactification
    [IsAffine S] [IsAffine X] [IsNormal X] (p : X ⟶ S) [LocallyOfFiniteType p] :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ S) (a : X ⟶ Y), IsIntegral Y ∧ IsNormal Y ∧
      IsProper q ∧ IsOpenImmersion a ∧ QuasiCompact a ∧ a ≫ q = p := by
  obtain ⟨D, q, a, _, _, _, _, _, ha, _⟩ :=
    exists_integral_compactification_over (𝟙 S) (𝟙 S) p p rfl
  have hn := isNagataScheme_of_locallyOfFiniteType_over_uliftInt (q ≫ r)
  let h := Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme
    _ hn
  let ν := D.normalization h
  have : IsFinite ν := Scheme.isFinite_normalization hn h
  obtain ⟨i, _, hi⟩ := exists_open_normalization_lift_of_finite h a
  have : QuasiCompact (i ≫ ν) := by rw [show i ≫ ν = a from hi]; infer_instance
  exact ⟨_, ν ≫ q, i, Scheme.isIntegral_normalizationScheme _ h,
    Scheme.isNormal_normalizationScheme _ h, inferInstance, inferInstance,
    QuasiCompact.of_comp i ν, by rw [← Category.assoc, show i ≫ ν = a from hi, ha]⟩

variable [IsDominant r]

include r in
/-- In characteristic zero the normal generic fibre of dimension
one is already smooth, so no purely inseparable base change is needed. -/
theorem exists_smooth_arithmetic_base_open
    [IsNormal X] (p : X ⟶ S) [IsProper p] {A : Scheme.{u}} [Nonempty A]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [SmoothOfRelativeDimension 1 (j ≫ p)] :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧ Smooth (pullback.snd p U.ι) := by
  have := r.arithmetic_locallyNoetherian
  have : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have : IsDominant (j ≫ p) := ⟨(j ≫ p).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant p := IsDominant.of_comp j p
  let η := genericPoint S
  have := r.arithmetic_generic_charZero
  have : IsIntegral (p.fiber η) := isIntegral_fiber_genericPoint p
  have : IsNormal (p.fiber η) := isNormal_of_flat_preimmersion (p.fiberι η)
  let q := p.fiberToSpecResidueField η
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd p (S.fromSpecResidueField η)))
  have : SmoothOfRelativeDimension 1 q := smooth_curve_of_normal (k := S.residueField η) q
    (generic_fiber_dimension_of_smooth_open p j)
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  exact exists_smooth_open_of_generic_square p (p.fiberι η) q
    (IsPullback.of_hasPullback p (S.fromSpecResidueField η))

open SmoothRelativeDimensionConstancy in
include r in
/-- A relative affine smooth curve over an arithmetic base admits a
smooth proper model after shrinking the base. The open and the proper
model are integral, without geometric connectedness assumptions. -/
theorem exists_arithmetic_open_model
    [IsAffine S] [IsAffine X] (hS : IsRegular S) (p : X ⟶ S)
    [SmoothOfRelativeDimension 1 p] :
    ∃ (B : S.Opens) (Y V : Scheme.{u}) (g : Y ⟶ B.toScheme)
        (l : V ⟶ Y) (e : V ⟶ X),
      IsIntegral B.toScheme ∧ IsAffine B.toScheme ∧ IsIntegral Y ∧ IsIntegral V ∧
      IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧ IsOpenImmersion e ∧
      IsPullback e (l ≫ g) p B.ι := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have := isNormal_of_isRegular X (isRegular_of_smooth p inferInstance hS)
  obtain ⟨D, q, a, _, _, _, _, _, ha⟩ := exists_normal_arithmetic_compactification r p
  have : SmoothOfRelativeDimension 1 (a ≫ q) := ha.symm ▸ inferInstance
  obtain ⟨B, hb, haB, _⟩ := exists_smooth_arithmetic_base_open r q a
  have : Nonempty B.toScheme := ⟨⟨_, hb⟩⟩
  have : IsAffine B.toScheme := haB
  let g := pullback.snd q B.ι
  let i := pullback.fst q B.ι
  let l := pullback.snd a i
  let e := pullback.fst a i
  have h : IsPullback e (l ≫ g) p B.ι := by
    rw [← ha]
    exact (IsPullback.of_hasPullback a i).paste_vert (IsPullback.of_hasPullback q B.ι)
  have hη : genericPoint X ∈ Set.range e := by
    have : IsDominant p := ⟨p.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
    obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback h (genericPoint X)
      ⟨_, hb⟩ (map_genericPoint_of_isDominant p)
    exact ⟨x, hx⟩
  have : Nonempty ↥(pullback a i) := hη.nonempty
  have : Nonempty ↥(pullback q B.ι) := Nonempty.map l inferInstance
  have := isIntegral_of_isOpenImmersion i
  have hl : SmoothOfRelativeDimension 1 (l ≫ g) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) h inferInstance
  exact ⟨B, _, _, g, l, e, isIntegral_of_isOpenImmersion B.ι, inferInstance,
    inferInstance, isIntegral_of_isOpenImmersion e, inferInstance,
    smoothOfRelativeDimension_of_irreducible_of_isOpenImmersion g 1 l hl, inferInstance,
    inferInstance, inferInstance, h⟩

end AlgebraicGeometry
