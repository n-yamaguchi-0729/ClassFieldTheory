/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ImageDimension
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Factorization
import Nyll.SchemeTheory.Morphisms.GenericPreimage
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel

/-! # Normalization of the closure of the image of an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T X : Scheme.{u}} [IsIntegral T] (m : CurveModel T)
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (f : T ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f]

include m in
/-- Even when the test map is not finite, a non-contracted test
factors dominantly through a normalized closed curve. -/
theorem exists_normalized_closure :
    ∃ (C : ClosedCurve p) (i : T ⟶ C.normalized),
      IsDominant i ∧ LocallyOfFiniteType i ∧ i ≫ C.inclusion = f := by
  have := m.normal
  have : IsIntegral f.image := isIntegral_image_of_isIntegral f
  let C : ClosedCurve p := ⟨f.ker, isIntegral_image_of_isIntegral f, dimension_image m p f,
    inferInstanceAs (LocallyOfFiniteType (f.imageι ≫ p))⟩
  have hg : Set.MapsTo f.toImage (genericPoints T) (genericPoints f.image) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant f.toImage
  have hf : ∃ i : T ⟶ C.normalized, i ≫ C.normalize = f.toImage :=
    (Scheme.existsUnique_lift_normalization C.finite_components f.toImage
      (fun t ↦ hg t.property)).exists
  obtain ⟨i, he⟩ := hf
  have hi : i ≫ C.inclusion = f := by
    rw [ClosedCurve.inclusion, ← Category.assoc, he]
    exact f.toImage_imageι
  have : LocallyOfFiniteType (i ≫ C.inclusion) := by rw [hi]; infer_instance
  refine ⟨C, i, ?_, locallyOfFiniteType_of_comp i C.inclusion, hi⟩
  have he' : i (genericPoint T) = genericPoint C.normalized := by
    apply C.normalize.eq_genericPoint_of_map_genericPoint
    rw [← Scheme.Hom.comp_apply, he]
    exact genericPoint_eq_of_isDominant f.toImage
  rw [isDominant_iff, DenseRange]
  apply Dense.mono _ (show Dense ({genericPoint C.normalized} : Set C.normalized) from
    dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec _)))
  exact Set.singleton_subset_iff.mpr ⟨_, he'⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
