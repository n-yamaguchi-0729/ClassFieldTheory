/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalizedClosure
import Nyll.SchemeTheory.FunctionFields.GenericFieldSource
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel

/-! # The horizontal curve through an algebraic point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

/-- An algebraic point in characteristic zero lies on a unique branch
of the normalization of its closure. Source automorphisms preserving
the point therefore preserve this lift. -/
theorem exists_algebraic_branch {Ω : Type u} [Field Ω] [CharZero Ω]
    [Algebra.IsAlgebraic ℚ Ω] (t : Spec (.of Ω) ⟶ X) :
    ∃ (C : ClosedCurve p) (w : Spec (.of Ω) ⟶ C.normalized),
      w ≫ C.inclusion = t ∧ C.inclusion (genericPoint _) = t (genericPoint _) ∧
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      ∀ e : Spec (.of Ω) ⟶ Spec (.of Ω), e ≫ t = t → e ≫ w = w := by
  let T := Spec (.of Ω)
  have : QuasiCompact t := by infer_instance
  have : IsIntegral t.image := isIntegral_image_of_isIntegral t
  have he : t.imageι (genericPoint t.image) = t (genericPoint T) := by
    rw [← genericPoint_eq_of_isDominant t.toImage, ← Scheme.Hom.comp_apply, t.toImage_imageι]
  have hn : ¬ IsClosed ({(t.imageι ≫ p) (genericPoint t.image)} :
      Set (Spec (.of (ULift.{u} ℤ)))) := by
    intro hc
    obtain ⟨k, _, _, c, _⟩ := Scheme.Hom.exists_vertical_structure (t.imageι ≫ p) hc
    obtain ⟨φ, _⟩ := Spec.homEquiv.symm.surjective (t.toImage ≫ c)
    have : CharZero k := (φ.hom : k →+* Ω).charZero
    exact not_finite k
  let e := EtaleFundamentalGroups.genericFieldSourceRingEquiv (𝟙 (Spec (.of Ω)))
  have hd : topologicalKrullDim t.image = 1 :=
    arithmetic_dimension_of_algebraic (t.imageι ≫ p) _ hn
      (e.toRingHom.comp (functionFieldMap t.toImage))
  let C : ClosedCurve p := ⟨t.ker, isIntegral_image_of_isIntegral t, hd,
    inferInstanceAs (LocallyOfFiniteType (t.imageι ≫ p))⟩
  have hg : Set.MapsTo t.toImage (genericPoints T) (genericPoints t.image) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro a ha
    simpa only [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant t.toImage
  have : IsNormal (Spec (.of Ω)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed Ω)
  have h : ∃! w : Spec (.of Ω) ⟶ C.normalized, w ≫ C.normalize = t.toImage :=
    Scheme.existsUnique_lift_normalization C.finite_components t.toImage
      (fun a ↦ hg a.property)
  obtain ⟨w, hw⟩ := h.exists
  have ht : w ≫ C.inclusion = t := by
    rw [ClosedCurve.inclusion, ← Category.assoc, hw]
    exact t.toImage_imageι
  refine ⟨C, w, ht, ?_, ?_, fun a ha ↦ ?_⟩
  · rw [ClosedCurve.inclusion, Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant C.normalize]
    exact he
  · rw [ClosedCurve.base, ClosedCurve.inclusion, Category.assoc,
      Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant C.normalize]
    exact hn
  · apply h.unique _ hw
    apply (cancel_mono C.ideal.subschemeι).mp
    rw [Category.assoc, Category.assoc]
    change a ≫ w ≫ C.inclusion = t.toImage ≫ t.imageι
    rw [ht, ha, t.toImage_imageι]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
