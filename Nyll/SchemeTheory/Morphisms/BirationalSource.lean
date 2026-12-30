/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField

/-! # Transport of presentations of the generic point along birational maps -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

/-- A presentation of the source function field also presents the target
function field, since the generic stalk map is an isomorphism. -/
theorem IsBirational.preimmersion_comp [IsIntegral X]
    {f : X ⟶ Y} (hf : IsBirational f) (x : Spec (.of K) ⟶ X)
    [IsDominant x] [IsPreimmersion x] : IsPreimmersion (x ≫ f) where
  isEmbedding := .of_subsingleton _
  stalkMap_surjective a := by
    have hm : x a ∈ genericPoints X := by
      rw [genericPoints_eq_singleton, Subsingleton.elim a (genericPoint _),
        genericPoint_eq_of_isDominant x]
      exact Set.mem_singleton _
    have := hf.isIso_stalkMap (x a) hm
    rw [Scheme.Hom.stalkMap_comp]
    exact (x.stalkMap_surjective a).comp
      (ConcreteCategory.bijective_of_isIso (f.stalkMap (x a))).2

/-- If a point still presents its residue field after composition, it
already presents its residue field on the intermediate scheme. -/
theorem isPreimmersion_of_field_comp (x : Spec (.of K) ⟶ X) (f : X ⟶ Y)
    [IsPreimmersion (x ≫ f)] : IsPreimmersion x where
  isEmbedding := .of_subsingleton _
  stalkMap_surjective a := by
    have h := (x ≫ f).stalkMap_surjective a
    rw [Scheme.Hom.stalkMap_comp] at h
    exact Function.Surjective.of_comp h

end AlgebraicGeometry
