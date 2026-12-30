/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Curves.RationalMapExtension

/-! # Extending a map defined on an open of a normal curve -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {U C Y : Scheme.{u}}

/-- A map from a nonempty open of a normal curve to a proper variety
extends over the whole curve, with the original restriction on the nose. -/
theorem extend_from_open_curve (p : C ⟶ Spec (.of k)) [IsCurve k p] [IsNormal C]
    (q : Y ⟶ Spec (.of k)) [IsProperVariety k q] [Nonempty U]
    (j : U ⟶ C) [IsOpenImmersion j] (m : U ⟶ Y) (h : m ≫ q = j ≫ p) :
    ∃ g : C ⟶ Y, g ≫ q = p ∧ j ≫ g = m := by
  have : IsIntegral C := (inferInstance : IsCurve k p).toIsVariety.toIsIntegral
  let r : C.PartialMap Y :=
    { domain := j.opensRange
      dense_domain := j.opensRange.isOpen.dense (Set.range_nonempty j)
      hom := j.isoOpensRange.inv ≫ m }
  have ho : r.IsOver p q := by
    constructor
    change (j.isoOpensRange.inv ≫ m) ≫ q = j.opensRange.ι ≫ p
    rw [Category.assoc, h, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  have : IsCurve k (Over.mk p).hom := inferInstanceAs (IsCurve k p)
  have : IsNormal (Over.mk p).left := inferInstanceAs (IsNormal C)
  have : IsProperVariety k (Over.mk q).hom := inferInstanceAs (IsProperVariety k q)
  obtain ⟨g, hg⟩ := (toRationalMap_bijective k (Over.mk p) (Over.mk q)).surjective
    ⟨r.toRationalMap, r, ho, rfl⟩
  have hw : g.left ≫ q = p := Over.w g
  have hr : r.equiv g.left.toPartialMap :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (congrArg Subtype.val hg.symm)
  have hm := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated p q hw).mp hr
  change j.isoOpensRange.inv ≫ m = j.opensRange.ι ≫ g.left at hm
  refine ⟨g.left, hw, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_hom_ι j, Category.assoc, ← hm,
    Iso.hom_inv_id_assoc]

end AlgebraicGeometry
