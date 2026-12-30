/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion
public import Nyll.SchemeTheory.Morphisms.CurveImage
import Nyll.SchemeTheory.FunctionFields.OpenImmersion
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! # Dominance and extension of constant maps to curves -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

attribute [local instance] IsVariety.toIsIntegral Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {C D R : Scheme.{u}}

/-- A nonconstant map from an integral scheme to an integral curve is dominant. -/
theorem Scheme.Hom.isDominant_of_nonconstant_to_curve [IsIntegral C] [IsIntegral D]
    (f : C ⟶ D) (hd : topologicalKrullDim D ≤ 1) (hn : ¬ (Set.range f).Subsingleton) :
    IsDominant f := by
  rw [isDominant_iff, DenseRange, dense_iff_closure_eq]
  by_contra h
  have hc := Stacks.Topology.Dimension.isClosed_singleton_of_mem_of_ne_univ hd
    isClosed_closure h (subset_closure (Set.mem_range_self (genericPoint C)))
  have ht : closure ({genericPoint C} : Set C) ⊆ f ⁻¹' {f (genericPoint C)} :=
    closure_minimal (Set.singleton_subset_iff.mpr rfl) (hc.preimage f.continuous)
  rw [isGenericPoint_def.mp (genericPoint_spec C)] at ht
  have he (x : C) : f x = f (genericPoint C) := ht (Set.mem_univ x)
  exact hn (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact (he x).trans (he y).symm)

/-- A morphism constant on a dominant test remains constant on the whole
target, since the image of a closed point is closed. -/
theorem Scheme.Hom.subsingleton_range_of_dominant [JacobsonSpace C] [Nonempty C]
    [JacobsonSpace R] (i : C ⟶ D) [IsDominant i] (f : D ⟶ R)
    [LocallyOfFiniteType (i ≫ f)] (h : (Set.range (i ≫ f)).Subsingleton) :
    (Set.range f).Subsingleton := by
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C))
    isClosed_univ.isLocallyClosed
  let y := (i ≫ f) x
  have hy : IsClosed ({y} : Set R) :=
    mem_closedPoints_iff.mp ((i ≫ f).closedPoints_subset_preimage_closedPoints hx)
  have hc : closure (Set.range i) ⊆ f ⁻¹' {y} := by
    apply closure_minimal _ (hy.preimage f.continuous)
    rintro _ ⟨a, rfl⟩
    exact h (Set.mem_range_self a) (Set.mem_range_self x)
  rw [i.denseRange.closure_eq] at hc
  have he (a : D) : f a = y := hc (Set.mem_univ a)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact (he a).trans (he b).symm

/-- A vertical map to a smooth curve extends across all missing points,
even when the target curve is not proper. -/
theorem exists_vertical_curve_completion [PerfectField k] (c : C ⟶ Spec (.of k))
    [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (r : R ⟶ Spec (.of k)) [IsCurve k r] [SmoothOfRelativeDimension 1 r]
    (f : C ⟶ R) (e : f ≫ r = c) (h : (Set.range f).Subsingleton) :
    ∃ (D : Scheme.{u}) (d : D ⟶ Spec (.of k)) (j : C ⟶ D) (b : D ⟶ R),
      IsCurve k d ∧ SmoothOfRelativeDimension 1 d ∧ IsProper d ∧
      IsOpenImmersion j ∧ j ≫ d = c ∧ j ≫ b = f := by
  obtain ⟨D, d, j, _, _, _, _, hj, he⟩ := exists_smooth_curve_completion c
  obtain ⟨P, s, a, _, _, _, _, ha, _⟩ := exists_smooth_curve_completion r
  obtain ⟨u, _, hu⟩ := he s (f ≫ a) (by rw [Category.assoc, ha, e])
  have := LocallyOfFiniteType.jacobsonSpace c
  have := LocallyOfFiniteType.jacobsonSpace s
  have : LocallyOfFiniteType (f ≫ r) := by rw [e]; infer_instance
  have := locallyOfFiniteType_of_comp f r
  have : LocallyOfFiniteType (j ≫ u) := by rw [hu]; infer_instance
  have hv : (Set.range u).Subsingleton := by
    apply j.subsingleton_range_of_dominant u
    rw [hu]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact congrArg a (h (Set.mem_range_self x) (Set.mem_range_self y))
  have hs : Set.range u ⊆ Set.range a := by
    let x := genericPoint C
    rintro _ ⟨w, rfl⟩
    refine ⟨f x, ?_⟩
    exact ((congrArg (fun l : C ⟶ P => l x) hu).symm).trans
      (hv (Set.mem_range_self (j x)) (Set.mem_range_self w))
  refine ⟨D, d, j, IsOpenImmersion.lift a u hs, inferInstance, inferInstance, inferInstance,
    inferInstance, hj, ?_⟩
  rw [← cancel_mono a, Category.assoc, IsOpenImmersion.lift_fac, hu]

end AlgebraicGeometry
