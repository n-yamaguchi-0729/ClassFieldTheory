/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.Construction.SmoothNormalization
public import Nyll.SchemeTheory.LocalGeometry.CurveThroughClosedPoints

/-! # A smooth proper curve mapping finitely through two closed points -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- The normalization of a given closed curve lifts both points, with the
residue degrees of these lifts allowed to change. -/
theorem exists_smooth_curve_of_irreducibleClosed
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (x y : closedPoints X)
    (Z : IrreducibleCloseds X) (hdim : topologicalKrullDim (Z : Set X) = 1)
    (hx : x.val ∈ Z) (hy : y.val ∈ Z) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (_ : IsFinite i) (_ : IsCurve k (i ≫ p))
      (_ : IsProper (i ≫ p)) (_ : SmoothOfRelativeDimension 1 (i ≫ p))
      (x' y' : closedPoints Y), i x'.val = x.val ∧ i y'.val = y.val := by
  obtain ⟨C, j, hj, hc, hp, a, b, ha, hb⟩ :=
    exists_curve_of_irreducibleClosed p x y Z hdim hx hy
  let Y := normalizationSchemeOverField k (j ≫ p)
  let ν : Y ⟶ C := normalizationOverField k (j ≫ p)
  obtain ⟨hf, hd, _, hY, hproper, hs⟩ := smooth_normalization_of_isCurve (j ≫ p)
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (ν ≫ j ≫ p)
  have lift (z : closedPoints C) : ∃ w : closedPoints Y, ν w.val = z.val := by
    obtain ⟨t, ht⟩ := ν.surjective z.val
    have hz : IsClosed ({z.val} : Set C) := z.property
    obtain ⟨w, hw, hwc⟩ := nonempty_inter_closedPoints (Z := ν ⁻¹' {z.val})
      ⟨t, ht⟩ (hz.preimage ν.continuous).isLocallyClosed
    exact ⟨⟨w, hwc⟩, hw⟩
  obtain ⟨x', hx⟩ := lift a
  obtain ⟨y', hy⟩ := lift b
  refine ⟨Y, ν ≫ j, inferInstance, ?_, ?_, ?_, x', y', ?_, ?_⟩
  · rw [Category.assoc]
    exact hY
  · rw [Category.assoc]
    exact hproper
  · rw [Category.assoc]
    exact hs
  · rw [Scheme.Hom.comp_apply, hx, ha]
  rw [Scheme.Hom.comp_apply, hy, hb]

/-- Over a perfect field, two distinct closed points of a proper irreducible scheme
lift to closed points of a smooth proper integral curve mapping finitely to it.
The residue fields of the lifted points may be larger. -/
theorem exists_smooth_curve_through_closedPoints
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (x y : closedPoints X) (hne : x ≠ y) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (_ : IsFinite i) (_ : IsCurve k (i ≫ p))
      (_ : IsProper (i ≫ p)) (_ : SmoothOfRelativeDimension 1 (i ≫ p))
      (x' y' : closedPoints Y), i x'.val = x.val ∧ i y'.val = y.val := by
  obtain ⟨Z, hd, hx, hy⟩ := exists_irreducibleClosed_curve_through p x y hne
  exact exists_smooth_curve_of_irreducibleClosed p x y Z hd hx hy

end AlgebraicGeometry
