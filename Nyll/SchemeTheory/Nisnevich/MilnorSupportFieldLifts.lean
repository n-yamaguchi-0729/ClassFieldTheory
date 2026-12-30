/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.UniqueLifts

/-! # The residue field and fibre of a pointed étale neighbourhood -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {x : X}

private theorem surjective_of_rational_section (y : Y)
    (φ : Y.residueField y ⟶ X.residueField (f y))
    (hs : (Spec.map φ ≫ Y.fromSpecResidueField y) ≫ f = X.fromSpecResidueField (f y)) :
    Function.Surjective (f.residueFieldMap y).hom := by
  have e : f.residueFieldMap y ≫ φ = 𝟙 _ := by
    rw [← Spec.map_inj, ← cancel_mono (X.fromSpecResidueField (f y)),
      Spec.map_comp, Category.assoc, f.SpecMap_residueFieldMap_fromSpecResidueField,
      Spec.map_id, Category.id_comp, ← Category.assoc, hs]
  intro z
  exact ⟨φ z, φ.hom.injective (ConcreteCategory.congr_hom e (φ z))⟩

/-- Lifting the residue-field point gives an actual isomorphism on residue fields. -/
theorem exists_residue_bijective (s : Spec (X.residueField x) ⟶ Y)
    (hs : s ≫ f = X.fromSpecResidueField x) :
    ∃ y : Y, f y = x ∧ Function.Bijective (f.residueFieldMap y).hom := by
  obtain ⟨⟨y, φ⟩, hφ⟩ := (SpecToEquivOfField (X.residueField x) Y).symm.surjective s
  change Spec.map φ ≫ Y.fromSpecResidueField y = s at hφ
  subst s
  have hy : f y = x := by
    let w : Spec (X.residueField x) := closedPoint (X.residueField x)
    have h := congrArg (fun t : Spec (X.residueField x) ⟶ X => t w) hs
    change f (Y.fromSpecResidueField y (Spec.map φ w)) = X.fromSpecResidueField x w at h
    rwa [fromSpecResidueField_apply, fromSpecResidueField_apply] at h
  subst x
  exact ⟨y, rfl, (f.residueFieldMap y).hom.injective, surjective_of_rational_section f y φ hs⟩

/-- The singleton lifting condition makes the entire set-theoretic fibre a singleton. -/
theorem preimage_singleton_of_unique {y : Y} (hy : f y = x)
    (h : UniqueFieldLifts f {x}) :
    f ⁻¹' ({x} : Set X) = {y} := by
  subst x
  obtain ⟨s, hs, _⟩ := h (X.fromSpecResidueField (f y)) (X.range_fromSpecResidueField _).le
  have he (z : Y) (hz : f z = f y) : z = s (closedPoint (X.residueField (f y))) := by
    let t := Spec.map (f.residueFieldMap z) ≫ X.fromSpecResidueField (f z)
    have ht : Set.range t ⊆ {f y} := by
      rintro _ ⟨w, rfl⟩
      exact (X.fromSpecResidueField_apply (f z) (Spec.map (f.residueFieldMap z) w)).trans hz
    let r := Spec.map (f.residueFieldMap z) ≫ Spec.map (X.residueFieldCongr hz.symm).hom
    have hr : r ≫ s ≫ f = t := by
      erw [hs]
      unfold r t
      rw [Category.assoc, residueFieldCongr_fromSpecResidueField]
    have hu : Y.fromSpecResidueField z = r ≫ s :=
      (h t ht).unique (f.SpecMap_residueFieldMap_fromSpecResidueField z).symm
        ((Category.assoc _ _ _).trans hr)
    let w := closedPoint (Y.residueField z)
    exact (Y.fromSpecResidueField_apply z w).symm.trans
      ((congrArg (fun l : Spec (Y.residueField z) ⟶ Y => l w) hu).trans
        (congrArg s (Subsingleton.elim (r w) _)))
  ext z
  exact ⟨fun hz => (he z hz).trans (he y rfl).symm, fun hz => congrArg f hz⟩

/-- Excision on the singleton determines the residue-field map at its unique preimage. -/
theorem residue_bijective_of_unique {y : Y} (hy : f y = x)
    (h : UniqueFieldLifts f {x}) :
    Function.Bijective (f.residueFieldMap y).hom := by
  obtain ⟨s, hs, _⟩ := h (X.fromSpecResidueField x) (X.range_fromSpecResidueField _).le
  obtain ⟨z, hz, hb⟩ := exists_residue_bijective f s hs
  have he : z ∈ f ⁻¹' ({x} : Set X) := hz
  rw [preimage_singleton_of_unique f hy h, Set.mem_singleton_iff] at he
  exact he ▸ hb

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
