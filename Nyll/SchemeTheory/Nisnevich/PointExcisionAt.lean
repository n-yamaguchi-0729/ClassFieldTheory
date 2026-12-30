/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointExcisionBase
public import Nyll.SchemeTheory.Nisnevich.SpreadSection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs

/-! # Shrinking an étale morphism at a residually trivial closed point -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y)

theorem exists_open_pointExcision_of_section {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (s : Z ⟶ Y) (hs : s ≫ f = i)
    (z : Z) (hz : s z = y) (hx : IsClosed ({f y} : Set X)) (he : EtaleAt f y) :
    ∃ (P : Scheme.{u}) (j : P ⟶ Y) (w : P), j w = y ∧ IsOpenImmersion j ∧
      Etale (j ≫ f) ∧ PointExcision (j ≫ f) (f y) w := by
  obtain ⟨U, _, hy, hU⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt f y he
  let D := s ⁻¹ᵁ U
  have hr : Set.range (D.ι ≫ s) ⊆ Set.range U.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    exact a.property
  let t := IsOpenImmersion.lift U.ι (D.ι ≫ s) hr
  have ht : t ≫ U.ι = D.ι ≫ s := IsOpenImmersion.lift_fac _ _ _
  have h : t ≫ U.ι ≫ f = D.ι ≫ i := by
    rw [← Category.assoc, ht, Category.assoc, hs]
  obtain ⟨E, hE, hu⟩ := exists_uniqueFieldLifts_of_section (U.ι ≫ f) i D t h
  let a : D.toScheme := ⟨z, show s z ∈ U from hz.symm ▸ hy⟩
  have ha : t a ∈ E := hE ⟨a, rfl⟩
  let w : E.toScheme := ⟨t a, ha⟩
  have hw : (E.ι ≫ U.ι) w = y :=
    (congrArg (fun r : D.toScheme ⟶ Y => r a) ht).trans hz
  have : Etale ((E.ι ≫ U.ι) ≫ f) := by rw [Category.assoc]; infer_instance
  refine ⟨E, E.ι ≫ U.ι, w, hw, inferInstance, inferInstance, congrArg f hw,
    ⊤, trivial, ?_⟩
  rw [Category.assoc, hx.closure_eq]
  refine (hu E le_rfl).mono (Set.inter_subset_right.trans (Set.singleton_subset_iff.mpr ?_))
  exact ⟨a, ha, (congrArg (fun r : Z ⟶ X => r z) hs).symm.trans (congrArg f hz)⟩

/-- An étale lift with unchanged residue field can be made the only lift
of all field-valued points supported at the given closed point. -/
theorem exists_open_pointExcision (hx : IsClosed ({f y} : Set X)) (he : EtaleAt f y)
    [IsIso (f.residueFieldMap y)] :
    ∃ (P : Scheme.{u}) (i : P ⟶ Y) (z : P), i z = y ∧ IsOpenImmersion i ∧
      Etale (i ≫ f) ∧ PointExcision (i ≫ f) (f y) z := by
  let t := Spec.map (inv (f.residueFieldMap y)) ≫ Y.fromSpecResidueField y
  have : IsClosedImmersion (X.fromSpecResidueField (f y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have h : t ≫ f = X.fromSpecResidueField (f y) := by
    unfold t
    rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  let z : Spec (X.residueField (f y)) := IsLocalRing.closedPoint (X.residueField (f y))
  refine exists_open_pointExcision_of_section f y (X.fromSpecResidueField (f y)) t h z ?_ hx he
  exact Y.fromSpecResidueField_apply y (Spec.map (inv (f.residueFieldMap y)) z)

end AlgebraicGeometry.Scheme.Nisnevich
