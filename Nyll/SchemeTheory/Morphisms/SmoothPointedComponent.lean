/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IrreducibleOfDominant
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-! # The component through a section of a smooth family -/

public section

universe u

open CategoryTheory CategoryTheory.Limits Topology

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {Y B : Scheme.{u}}

/-- The image of a section over a connected smooth base lies in a single
open and closed integral component of the total space. -/
theorem Smooth.exists_integral_component_of_section [ConnectedSpace B]
    (p : B ⟶ Spec (.of k)) [Smooth p] (f : Y ⟶ B) [Smooth f]
    (σ : B ⟶ Y) (hσ : σ ≫ f = 𝟙 B) :
    ∃ U : Y.Opens, IsClosedImmersion U.ι ∧ IsIntegral U.toScheme ∧
      ∃ s : B ⟶ U.toScheme, s ≫ U.ι = σ ∧ s ≫ U.ι ≫ f = 𝟙 _ := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have hc := Stacks.Chow.isClopen_irreducibleComponent_of_smooth (f ≫ p) (σ b)
  let U : Y.Opens := ⟨irreducibleComponent (σ b), hc.isOpen⟩
  have : IrreducibleSpace U.toScheme :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hr : Set.range σ.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact (isPreconnected_range σ.continuous).subset_isClopen hc
      ⟨σ b, ⟨b, rfl⟩, mem_irreducibleComponent⟩
  let s := IsOpenImmersion.lift U.ι σ hr
  have hs : s ≫ U.ι = σ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, IsClosedImmersion.of_isPreimmersion _ ?_,
    isIntegral_of_smooth_of_preconnectedSpace (U.ι ≫ f ≫ p), s, hs, ?_⟩
  · rw [Scheme.Opens.range_ι]
    exact hc.isClosed
  · rw [← Category.assoc, hs, hσ]

/-- Smoothness and a section give geometric integrality on a nonempty open
of the base when the total space is irreducible. Properness is unnecessary. -/
theorem Smooth.exists_geometricallyIntegral_of_section
    [IrreducibleSpace Y] [IrreducibleSpace B] (f : Y ⟶ B) [Smooth f] [QuasiCompact f]
    (σ : B ⟶ Y) (hσ : σ ≫ f = 𝟙 B) :
    ∃ U : B.Opens, Nonempty U.toScheme ∧ GeometricallyIntegral (f ∣_ U) := by
  have hd : DenseRange f.base := Function.Surjective.denseRange fun b ↦
    ⟨σ b, by rw [← Scheme.Hom.comp_apply, hσ]; rfl⟩
  let η := genericPoint B
  have : IrreducibleSpace (f.fiber η) :=
    f.irreducibleSpace_fiber_of_denseRange hd (genericPoint_spec B)
  let q := f.fiberToSpecResidueField η
  have : Smooth q := inferInstanceAs (Smooth (pullback.snd f (B.fromSpecResidueField η)))
  let s : Spec (B.residueField η) ⟶ f.fiber η :=
    pullback.lift (B.fromSpecResidueField η ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hs : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have : GeometricallyConnected q := geometricallyConnected_of_connectedSpace_of_section q s hs
  have := Smooth.geometricallyIntegral_of_geometricallyConnected q
  obtain ⟨U, hU, hi⟩ := geometricallyIrreducibleAfterShrinking f inferInstance
    inferInstance inferInstance η (genericPoint_spec B)
    (inferInstanceAs (GeometricallyIrreducible q))
  have : GeometricallyReduced (f ∣_ U) := geometricallyReduced_of_smooth _
  exact ⟨U, hU, GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _⟩

end AlgebraicGeometry
