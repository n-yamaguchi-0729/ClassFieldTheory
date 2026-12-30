/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalBase
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModelGeometry
public import Nyll.SchemeTheory.Morphisms.ArithmeticDimension
import Nyll.SchemeTheory.Morphisms.QuasiFiniteImage
import Nyll.SchemeTheory.FunctionFields.GenericFieldSource
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel

/-! # Open curves have one-dimensional closures in arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T X : Scheme.{u}} [IsIntegral T] (m : CurveModel T)
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (f : T ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f]

/-- A vertical image inherits a structure over the same prime field. -/
theorem vertical_structure_of_generic [IsIntegral X]
    (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) (h : p (genericPoint X) = v.val) :
    ∃ d : X ⟶ Spec (.of (PrimeField v)), LocallyOfFiniteType d ∧ d ≫ primeMap v = p := by
  have hl : (primeMap v).ker ≤ p.ker := by
    apply Scheme.IdealSheafData.le_ker_of_range_subset_support
    apply Set.Subset.trans _ (primeMap v).range_subset_ker_support
    rw [show Set.range (primeMap v) = {v.val} from Scheme.range_fromSpecResidueField _]
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map p.continuous).mem_closed v.property h
  let d := IsClosedImmersion.lift (primeMap v) p hl
  have he : d ≫ primeMap v = p := IsClosedImmersion.lift_fac _ _ _
  have : LocallyOfFiniteType (d ≫ primeMap v) := by rw [he]; infer_instance
  exact ⟨d, locallyOfFiniteType_of_comp d (primeMap v), he⟩

include m p in
theorem dimension_of_dominant_model [IsIntegral X] [IsDominant f] :
    topologicalKrullDim X = 1 := by
  have hb : p (genericPoint X) = specULiftZIsTerminal.from T (genericPoint T) := by
    rw [specULiftZIsTerminal.hom_ext p (specULiftZIsTerminal.from X), generic_base_eq f]
  have hd := m.dimension
  cases m with
  | vertical v c =>
    obtain ⟨d, h, _⟩ := vertical_structure_of_generic p v (hb.trans (vertical_base v c _))
    exact (topologicalKrullDim_eq_of_dominant_quasiFinite d f).trans hd
  | horizontal K j =>
    have he : ¬ IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
      rw [hb]
      exact horizontal_base K j
    let e := EtaleFundamentalGroups.genericFieldSourceRingEquiv (Arithmetic.genericSource K j)
    exact arithmetic_dimension_of_algebraic p _ he (e.toRingHom.comp (functionFieldMap f))

include m p in
theorem dimension_image : topologicalKrullDim f.image = 1 := by
  have : IsIntegral f.image := isIntegral_image_of_isIntegral f
  have : QuasiCompact (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : QuasiCompact f.toImage := QuasiCompact.of_comp f.toImage f.imageι
  have : LocallyOfFiniteType (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : LocallyOfFiniteType f.toImage := locallyOfFiniteType_of_comp f.toImage f.imageι
  have : LocallyQuasiFinite (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : LocallyQuasiFinite f.toImage := LocallyQuasiFinite.of_comp f.toImage f.imageι
  exact dimension_of_dominant_model m (f.imageι ≫ p) f.toImage

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
