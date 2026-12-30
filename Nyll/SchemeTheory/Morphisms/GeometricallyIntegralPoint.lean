/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.KrullDimension
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections

/-! # Zero-dimensional geometrically integral proper schemes over fields -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- A zero-dimensional irreducible scheme has just one point. -/
theorem Scheme.subsingleton_of_topologicalKrullDim_le_zero
    (X : Scheme.{u}) [IrreducibleSpace X] (h : topologicalKrullDim X ≤ 0) :
    Subsingleton X := by
  have hm := Order.krullDim_nonpos_iff_forall_isMax.mp h
  have hc (x : X) : closure ({x} : Set X) = Set.univ := by
    let Z : IrreducibleCloseds X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let T : IrreducibleCloseds X :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    have hz : Z ≤ T := Set.subset_univ _
    exact congrArg (fun W : IrreducibleCloseds X ↦ (W : Set X)) (hz.antisymm (hm Z hz))
  exact ⟨fun x y ↦ (inseparable_iff_closure_eq.mpr ((hc x).trans (hc y).symm)).eq⟩

/-- A proper geometrically integral scheme of dimension zero is the spectrum
of its ground field via the given structure morphism, without a smoothness assumption. -/
theorem GeometricallyIntegral.isIso_of_topologicalKrullDim_le_zero
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsProper p] [GeometricallyIntegral p] (h : topologicalKrullDim X ≤ 0) : IsIso p := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : Subsingleton X := X.subsingleton_of_topologicalKrullDim_le_zero h
  have := isIso_globalSections_of_geometricallyIntegral k p
  have : IsIso p.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv _
  have : IsIso (p ≫ (Spec (.of k)).isoSpec.hom) := by
    rw [← Scheme.isoSpec_hom_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right p (Spec (.of k)).isoSpec.hom

end AlgebraicGeometry
