/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFactorization
import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Uniqueness of the closed curve and the normalization map -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- A finite map between integral schemes of dimension one is surjective.
The generic point cannot map to a closed point. -/
theorem surjective_of_finite_curves [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f]
    (hY : topologicalKrullDim Y = 1) (hX : topologicalKrullDim X = 1) :
    Surjective f := by
  have he : f (genericPoint Y) = genericPoint X := by
    by_contra h
    have hc := Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint
      X hX h
    have hYc : IsClosed ({genericPoint Y} : Set Y) :=
      f.preimage_closedPoints_subset_closedPoints (a := genericPoint Y) hc
    have hpt (x : Y) : x = genericPoint Y := (genericPoint_specializes x).mem_closed hYc rfl
    have : Subsingleton Y := ⟨fun a b ↦ (hpt a).trans (hpt b).symm⟩
    exact zero_ne_one ((topologicalKrullDim_eq_zero_of_subsingleton (Y := Y)).symm.trans hY)
  exact ⟨fun x ↦ (genericPoint_specializes x).mem_closed f.isClosedMap.isClosed_range
    ⟨genericPoint Y, he⟩⟩

namespace ClosedCurve

variable {p : X ⟶ Spec (.of k)} (C : ClosedCurve p)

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
  have := surjective_of_finite_curves f hd (IsCurve.topologicalKrullDim_eq_one (f := C.base))
  have := surjective_of_finite_curves g hd (IsCurve.topologicalKrullDim_eq_one (f := D.base))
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
  have := surjective_of_finite_curves f hd (IsCurve.topologicalKrullDim_eq_one (f := C.base))
  have he : f ≫ C.normalize = g ≫ C.normalize := by
    apply (cancel_mono C.ideal.subschemeι).mp
    rwa [Category.assoc, Category.assoc]
  have hg : Set.MapsTo (f ≫ C.normalize) (genericPoints Y) (genericPoints C.ideal.subscheme) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff] using
      genericPoint_eq_of_isDominant (f ≫ C.normalize)
  have hl := Scheme.existsUnique_lift_normalization
    (finite_irreducibleComponents_of_locallyOfFiniteType k C.structureMap)
    (f ≫ C.normalize) (fun t ↦ hg t.property)
  exact hl.unique (y₁ := f) (y₂ := g) rfl he.symm

end ClosedCurve

end HigherDimensionalClassFieldTheory.Wiesend
