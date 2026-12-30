/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClosedCurve
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Factoring finite curve tests through the normalization of their image -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- First pass from a finite map of a one-dimensional integral scheme
to the actual closed curve defined by its scheme-theoretic image. -/
theorem isCurve_image [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    (hd : topologicalKrullDim Y = 1) : IsCurve k (i.imageι ≫ p) := by
  have : IsFinite (i.toImage ≫ i.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
  have : IsFinite i.toImage := IsFinite.of_comp i.toImage i.imageι
  have : Surjective i.toImage :=
    surjective_of_isDominant_of_isClosed_range _ i.toImage.isClosedMap.isClosed_range
  exact { toIsIntegral := isIntegral_image_of_isIntegral i
          topologicalKrullDim_eq_one :=
            (topologicalKrullDim_eq_of_isIntegralHom_of_surjective i.toImage).symm.trans hd }

omit [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] in
/-- Factor a dominant map to the scheme-theoretic image through its
normalization. The map to the ambient scheme need not be proper. -/
theorem exists_lift_normalized [IsIntegral Y] [IsNormal Y]
    (i : Y ⟶ X) [QuasiCompact i] (hc : IsCurve k (i.imageι ≫ p)) :
    ∃ (C : ClosedCurve p) (f : Y ⟶ C.normalized), f ≫ C.inclusion = i := by
  let C : ClosedCurve p := ⟨i.ker, hc⟩
  have : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have hg : Set.MapsTo i.toImage (genericPoints Y) (genericPoints i.image) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant i.toImage
  have hf : ∃ f : Y ⟶ C.normalized, f ≫ C.normalize = i.toImage :=
    (Scheme.existsUnique_lift_normalization
      (finite_irreducibleComponents_of_locallyOfFiniteType k C.structureMap) i.toImage
      (fun t ↦ hg t.property)).exists
  obtain ⟨f, he⟩ := hf
  have hi : f ≫ C.inclusion = i := by
    rw [ClosedCurve.inclusion, ← Category.assoc, he]
    exact i.toImage_imageι
  exact ⟨C, f, hi⟩

/-- Factor any finite morphism from a normal integral curve through the
specific normalization used in the Wiesend presentation. -/
theorem exists_normalized_factor [IsIntegral Y] [IsNormal Y]
    (i : Y ⟶ X) [IsFinite i] (hd : topologicalKrullDim Y = 1) :
    ∃ (C : ClosedCurve p) (f : Y ⟶ C.normalized), IsFinite f ∧ f ≫ C.inclusion = i := by
  obtain ⟨C, f, hi⟩ := exists_lift_normalized p i (isCurve_image p i hd)
  have : IsFinite (f ≫ C.inclusion) := hi.symm ▸ inferInstanceAs (IsFinite i)
  exact ⟨C, f, IsFinite.of_comp f C.inclusion, hi⟩

/-- Every smooth curve used in the incidence condition of covering data
is eligible for the normalization factorization. -/
theorem exists_smooth_curve_factor [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] :
    ∃ (C : ClosedCurve p) (f : Y ⟶ C.normalized), IsFinite f ∧ f ≫ C.inclusion = i := by
  have : Smooth (i ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have := Smooth.isNormalIntegral_of_isIntegral (i ≫ p)
  have := IsNormalIntegral.isNormal Y
  exact exists_normalized_factor p i
    (by simpa only [Nat.cast_one] using
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (i ≫ p) 1)

end HigherDimensionalClassFieldTheory.Wiesend
