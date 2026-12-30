/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalizedClosure
public import Nyll.SchemeTheory.LocalGeometry.ImmediateSpecialization
public import Nyll.SchemeTheory.Cycles.Zero.IntegerSituation
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel

/-! # Incidence with a prescribed point and open on arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T X : Scheme.{u}}

/-- A preimmersion through a point supplies a section over its own
residue field. -/
theorem exists_residue_lift (i : T ⟶ X) [IsPreimmersion i] (t : T) {x : X} (ht : i t = x) :
    ∃ j : Spec (X.residueField x) ⟶ T, j ≫ i = X.fromSpecResidueField x := by
  subst x
  have := isIso_residueFieldMap_of_isPreimmersion i t
  refine ⟨inv (Spec.map (i.residueFieldMap t)) ≫ T.fromSpecResidueField t, ?_⟩
  rw [Category.assoc, ← i.SpecMap_residueFieldMap_fromSpecResidueField, IsIso.inv_hom_id_assoc]

variable (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

/-- The scheme-theoretic image of a normal test is a curve as soon
as its generic point specializes immediately to a closed point. -/
theorem exists_incident_of_immediate [IsIntegral T] [IsNormal T] (i : T ⟶ X)
    [QuasiCompact i] (x : closedPoints X)
    (h : IsImmediateSpecialization (i (genericPoint T)) x.val) :
    ∃ (C : ClosedCurve p) (j : T ⟶ C.normalized), j ≫ C.inclusion = i ∧
      C.inclusion (genericPoint _) = i (genericPoint T) := by
  have : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have he : i.imageι (genericPoint i.image) = i (genericPoint T) := by
    rw [← genericPoint_eq_of_isDominant i.toImage, ← Scheme.Hom.comp_apply, i.toImage_imageι]
  have hd : topologicalKrullDim i.image = 1 :=
    Stacks.Chow.arithmetic_dimension_one_of_immediate p i.imageι x (he.symm ▸ h)
  let C : ClosedCurve p := ⟨i.ker, isIntegral_image_of_isIntegral i, hd,
    inferInstanceAs (LocallyOfFiniteType (i.imageι ≫ p))⟩
  have hg : Set.MapsTo i.toImage (genericPoints T) (genericPoints i.image) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro a ha
    simpa only [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant i.toImage
  have hf : ∃ j : T ⟶ C.normalized, j ≫ C.normalize = i.toImage :=
    (Scheme.existsUnique_lift_normalization C.finite_components i.toImage
      (fun t ↦ hg t.property)).exists
  obtain ⟨j, hj⟩ := hf
  refine ⟨C, j, ?_, ?_⟩
  · rw [ClosedCurve.inclusion, ← Category.assoc, hj]
    exact i.toImage_imageι
  · rw [ClosedCurve.inclusion, Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant C.normalize]
    exact he

/-- A regular non-generic closed point lifts with multiplicity one to
the normalized curve, whose generic point belongs to the chosen open. -/
theorem exists_incident_meeting [IsIntegral X] (x : closedPoints X)
    (hx : x.val ≠ genericPoint X) (hr : IsRegularLocalRing (X.presheaf.stalk x.val))
    (U : X.Opens) (hu : genericPoint X ∈ U) :
    ∃ (C : ClosedCurve p) (y : Spec (X.residueField x.val) ⟶ C.normalized),
      y ≫ C.inclusion = X.fromSpecResidueField x.val ∧ C.inclusion (genericPoint _) ∈ U := by
  have := p.arithmetic_locallyNoetherian
  obtain ⟨A, _, _, _, i, _, hi, hiu, hix⟩ := exists_dvr_specialization hx hr U hu
  have : IsNormal (Spec (.of A)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed A)
  obtain ⟨C, j, hj, he⟩ := exists_incident_of_immediate p i x hix
  obtain ⟨w, hw⟩ := exists_residue_lift i _ hi
  exact ⟨C, w ≫ j, by rw [Category.assoc, hj, hw], he.symm ▸ hiu⟩


/-- A horizontal curve with a branch rational over the given point,
meeting a prescribed nonempty open. Removing the special fibre from
the open rules out every vertical curve through the point. -/
theorem exists_horizontal_meeting [IsIntegral X] [IsDominant p] [QuasiCompact p] [IsSeparated p]
    (x : closedPoints X) (hr : IsRegularLocalRing (X.presheaf.stalk x.val))
    (U : X.Opens) (hu : genericPoint X ∈ U) :
    ∃ (C : ClosedCurve p) (y : Spec (X.residueField x.val) ⟶ C.normalized),
      y ≫ C.inclusion = X.fromSpecResidueField x.val ∧ C.inclusion (genericPoint _) ∈ U ∧
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
  have := jacobsonSpace_spec_uliftInt.{u}
  have hc : IsClosed ({p x.val} : Set (Spec (.of (ULift.{u} ℤ)))) :=
    p.closedPoints_subset_preimage_closedPoints x.property
  have hn : p (genericPoint X) ≠ p x.val := by
    intro h
    exact p.arithmetic_generic_nonclosed (h.symm ▸ hc)
  let V : X.Opens := ⟨(p ⁻¹' {p x.val})ᶜ, (hc.preimage p.continuous).isOpen_compl⟩
  obtain ⟨C, y, hy, ⟨hyu, hyv⟩⟩ := exists_incident_meeting p x
    (fun h ↦ hn (congrArg p h.symm)) hr (U ⊓ V) ⟨hu, hn⟩
  refine ⟨C, y, hy, hyu, ?_⟩
  intro h
  let t := genericPoint (Spec (X.residueField x.val))
  have he : C.inclusion (y t) = x.val := by
    rw [← Scheme.Hom.comp_apply, hy, Scheme.fromSpecResidueField_apply]
  have hs := (genericPoint_specializes (y t)).map C.base.continuous
  have hh : C.base (y t) = C.base (genericPoint _) := hs.mem_closed h rfl
  apply hyv
  exact hh.symm.trans (congrArg p he)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
