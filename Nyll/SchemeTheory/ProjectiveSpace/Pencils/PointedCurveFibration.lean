/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.SchemeTheory.Morphisms.ProjectivePullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IrreducibleOfDominant

/-! # A pointed curve fibration birational to a variety -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A smooth projective family of curves with a section over an affine open
of the projective line. Its total space maps to the original variety and
restricts to an isomorphism of dense opens, exhibited by the common open `U`. -/
structure PointedCurveFibration (p : X ⟶ Spec (.of k)) where
  /-- The parameter curve. -/
  W : Scheme.{u}
  /-- The chosen parameter chart is affine. -/
  affine : IsAffine W
  /-- The parameter curve is integral. -/
  integralBase : IsIntegral W
  /-- The coordinate embedding into the projective line. -/
  j : W ⟶ projectiveSpaceOver 1 (Spec (.of k))
  /-- The coordinates describe an open chart. -/
  chart : IsOpenImmersion j
  /-- The structure map of the parameter curve. -/
  toBase : W ⟶ Spec (.of k)
  /-- The chart is defined over the ground field. -/
  chart_over : j ≫ (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) = toBase
  /-- The parameter scheme is a smooth curve. -/
  smoothBase : SmoothOfRelativeDimension 1 toBase
  /-- The parameter curve is geometrically integral. -/
  geometricBase : GeometricallyIntegral toBase
  /-- The total space of the family. -/
  Y : Scheme.{u}
  /-- The family has integral total space. -/
  integral : IsIntegral Y
  /-- The morphism assigning a parameter to each point of the total space. -/
  π : Y ⟶ W
  /-- The family is projective over the parameter curve. -/
  projective : IsProjectiveMorphism π
  /-- Every member is a smooth curve. -/
  smooth : SmoothOfRelativeDimension 1 π
  /-- Every member is geometrically integral. -/
  fibres : GeometricallyIntegral π
  /-- A marked point varying with the parameter. -/
  σ : W ⟶ Y
  /-- The marked point belongs to its fibre. -/
  section_comp : σ ≫ π = 𝟙 W
  /-- The map to the original variety. -/
  i : Y ⟶ X
  /-- The total space maps to the variety over the ground field. -/
  comm : i ≫ p = π ≫ toBase
  /-- The incidence map embeds the family as a closed subscheme of the relative product. -/
  closed_embedding : IsClosedImmersion (pullback.lift i π comm)
  /-- The total space dominates the original variety. -/
  dominant : IsDominant i
  /-- The common open of the two models. -/
  U : Scheme.{u}
  /-- The map from the common open to the total space. -/
  e : U ⟶ Y
  /-- The common open embeds into the family. -/
  open_source : IsOpenImmersion e
  /-- The common open is dense in the family. -/
  dense_source : IsDominant e
  /-- The common open embeds into the original variety. -/
  open_target : IsOpenImmersion (e ≫ i)
  /-- The common open is dense in the original variety. -/
  dense_target : IsDominant (e ≫ i)

namespace PointedCurveFibration

/-- The total space remains integral after every field extension. -/
theorem geometricallyIntegral {p : X ⟶ Spec (.of k)} (F : PointedCurveFibration p) :
    GeometricallyIntegral (F.π ≫ F.toBase) := by
  have := F.smooth
  have := F.smoothBase
  have := F.fibres
  have := F.geometricBase
  have : Smooth F.π := SmoothOfRelativeDimension.smooth 1 F.π
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 F.toBase
  have := GeometricallyIrreducible.comp F.π F.toBase
  have := geometricallyConnected_of_geometricallyIrreducible (F.π ≫ F.toBase)
  exact Smooth.geometricallyIntegral_of_geometricallyConnected _

/-- The common open identifies the local rings at the generic points. -/
theorem birational [IrreducibleSpace X] {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p) : IsBirational F.i := by
  have := F.integral
  have := F.open_source
  have := F.open_target
  have := F.dense_source
  have := F.dominant
  simp only [isBirational_iff, genericPoints_eq_singleton, Set.bijOn_singleton,
    Set.mem_singleton_iff, forall_eq]
  refine ⟨F.i.base_genericPoint_eq_of_denseRange F.i.denseRange (genericPoint_spec X), ?_⟩
  obtain ⟨u, -⟩ := F.e.denseRange.exists_mem_open isOpen_univ Set.univ_nonempty
  obtain ⟨v, hv⟩ : genericPoint F.Y ∈ Set.range F.e.base :=
    (genericPoint_specializes (F.e u)).mem_open F.e.isOpenEmbedding.isOpen_range
      ⟨u, rfl⟩
  rw [← hv]
  have : IsIso (F.i.stalkMap (F.e v) ≫ F.e.stalkMap v) := by
    have h : IsIso ((F.e ≫ F.i).stalkMap v) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h
    exact h
  exact IsIso.of_isIso_comp_right (F.i.stalkMap (F.e v)) (F.e.stalkMap v)

end PointedCurveFibration

end AlgebraicGeometry
