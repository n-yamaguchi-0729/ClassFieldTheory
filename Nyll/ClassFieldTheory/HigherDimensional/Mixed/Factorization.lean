/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ClosedCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFactorUnique
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # Canonical factorization of finite arithmetic curve tests -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

/-- The normalization of the actual scheme-theoretic image. -/
theorem exists_normalized_factor [IsIntegral Y] [IsNormal Y]
    (i : Y ⟶ X) [IsFinite i] (hd : topologicalKrullDim Y = 1) :
    ∃ (C : ClosedCurve p) (f : Y ⟶ C.normalized), IsFinite f ∧ f ≫ C.inclusion = i := by
  have : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have : IsFinite (i.toImage ≫ i.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
  have : IsFinite i.toImage := IsFinite.of_comp i.toImage i.imageι
  have : Surjective i.toImage :=
    surjective_of_isDominant_of_isClosed_range _ i.toImage.isClosedMap.isClosed_range
  let C : ClosedCurve p := ⟨i.ker, isIntegral_image_of_isIntegral i,
    (topologicalKrullDim_eq_of_isIntegralHom_of_surjective i.toImage).symm.trans hd,
    inferInstanceAs (LocallyOfFiniteType (i.imageι ≫ p))⟩
  have hg : Set.MapsTo i.toImage (genericPoints Y) (genericPoints i.image) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant i.toImage
  have hf : ∃ f : Y ⟶ C.normalized, f ≫ C.normalize = i.toImage :=
    (Scheme.existsUnique_lift_normalization C.finite_components i.toImage
      (fun t ↦ hg t.property)).exists
  obtain ⟨f, he⟩ := hf
  have hi : f ≫ C.inclusion = i := by
    rw [ClosedCurve.inclusion, ← Category.assoc, he]
    exact i.toImage_imageι
  have : IsFinite (f ≫ C.inclusion) := hi.symm ▸ inferInstanceAs (IsFinite i)
  exact ⟨C, f, IsFinite.of_comp f C.inclusion, hi⟩

namespace ClosedCurve

variable {p} (C : ClosedCurve p)
omit [LocallyOfFiniteType p]

/-- Each normalization has image the entire original closed curve. -/
theorem range_inclusion : Set.range C.inclusion = (C.ideal.support : Set X) := by
  rw [← C.ideal.range_subschemeι]
  change Set.range (C.ideal.subschemeι ∘ C.normalize) = _
  exact Function.Surjective.range_comp C.normalize.surjective _

variable [IsIntegral Y] (hd : topologicalKrullDim Y = 1)

include hd in
/-- The image determines the curve index, independent of the factorization. -/
theorem eq_of_factors (D : ClosedCurve p) (f : Y ⟶ C.normalized) [IsFinite f]
    (g : Y ⟶ D.normalized) [IsFinite g] (h : f ≫ C.inclusion = g ≫ D.inclusion) : C = D := by
  have := surjective_of_finite_curves f hd C.dimension_normalized
  have := surjective_of_finite_curves g hd D.dimension_normalized
  apply support_injective
  apply SetLike.ext'
  rw [← C.range_inclusion, ← D.range_inclusion, ← f.surjective.range_comp C.inclusion,
    ← g.surjective.range_comp D.inclusion]
  exact congrArg (fun i : Y ⟶ X ↦ Set.range i) h

include hd in
/-- A finite map to the normalization is determined by its composite
with the map to the ambient scheme. -/
theorem factor_unique [IsNormal Y] (f g : Y ⟶ C.normalized) [IsFinite f]
    (h : f ≫ C.inclusion = g ≫ C.inclusion) : f = g := by
  have := surjective_of_finite_curves f hd C.dimension_normalized
  have he : f ≫ C.normalize = g ≫ C.normalize := by
    apply (cancel_mono C.ideal.subschemeι).mp
    rwa [Category.assoc, Category.assoc]
  have hg : Set.MapsTo (f ≫ C.normalize) (genericPoints Y) (genericPoints C.ideal.subscheme) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant (f ≫ C.normalize)
  have hl := Scheme.existsUnique_lift_normalization
    C.finite_components
    (f ≫ C.normalize) (fun t ↦ hg t.property)
  exact hl.unique (y₁ := f) (y₂ := g) rfl he.symm

end ClosedCurve

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
