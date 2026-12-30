/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-! # Integral neighbourhoods and multisections over regular bases -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {S X : Scheme.{u}}

/-- Normal components are open and closed, and an entire connected
test scheme is contained in the component of any one of its points. -/
theorem IsNormal.exists_clopen_integral_nhd
    [IsLocallyNoetherian X] [IsNormal X] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsClosed (U : Set X) ∧ IsIntegral U.toScheme := by
  obtain ⟨ι, Y, -, hi, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).mp inferInstance
  obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk Y).surjective (e.hom x)
  let j := Sigma.ι Y i ≫ e.inv
  have hj : j y = x := by
    change e.inv (Sigma.ι Y i y) = x
    rw [← sigmaMk_mk, hy, ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  have := hi i
  have hc : IsClosed (Set.range j) := by
    have hr : Set.range j =
        e.inv '' ((sigmaMk Y) '' (Set.range (@Sigma.mk ι (fun k ↦ ↥(Y k)) i))) := by
      rw [← Set.range_comp, ← Set.range_comp]
      exact congrArg Set.range (funext fun a ↦ congrArg e.inv (sigmaMk_mk Y i a).symm)
    rw [hr]
    exact e.inv.isClosedMap _ ((sigmaMk Y).isClosedMap _ isClosed_range_sigmaMk)
  exact ⟨j.opensRange, ⟨y, hj⟩, hc, IsIntegral.of_isIso j.isoOpensRange.hom⟩

/-- Normal arithmetic schemes have affine integral neighbourhoods. -/
theorem IsNormal.exists_isAffineOpen_isIntegral_nhd
    [IsLocallyNoetherian X] [IsNormal X] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsIntegral U.toScheme := by
  obtain ⟨V, hv, -, hV⟩ := IsNormal.exists_clopen_integral_nhd x
  obtain ⟨U, hu, hx, hs⟩ := exists_isAffineOpen_mem_and_subset hv
  have : Nonempty U.toScheme := ⟨⟨x, hx⟩⟩
  exact ⟨U, hx, hu, isIntegral_of_isOpenImmersion (X.homOfLE (show U ≤ V from hs))⟩

/-- After replacing the base by an integral affine étale neighbourhood,
a nonempty smooth morphism has a section. -/
theorem IsRegular.exists_affine_multisection (hS : IsRegular S) [Nonempty X]
    (f : X ⟶ S) [Smooth f] :
    ∃ (B : Scheme.{u}) (b : B ⟶ S) (s : B ⟶ X),
      IsIntegral B ∧ IsAffine B ∧ Etale b ∧ s ≫ f = b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨D, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth f (f x) ⟨x, rfl⟩
  have hD := isRegular_of_smooth D.toBase inferInstance hS
  have := (isRegular_iff_regular_stalks _).mp hD |>.1
  have := isNormal_of_isRegular _ hD
  obtain ⟨U, -, hu, h⟩ := IsNormal.exists_isAffineOpen_isIntegral_nhd D.point
  exact ⟨U.toScheme, U.ι ≫ D.toBase, U.ι ≫ g, h, hu, inferInstance, by rw [Category.assoc, hg]⟩

/-- A smooth family over a regular connected base has an integral
clopen component containing the given section. -/
theorem IsRegular.exists_integral_component_of_section [ConnectedSpace S]
    (hS : IsRegular S) (f : X ⟶ S) [Smooth f] (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S) :
    ∃ U : X.Opens, IsClosedImmersion U.ι ∧ IsIntegral U.toScheme ∧
      ∃ s : S ⟶ U.toScheme, s ≫ U.ι = σ ∧ s ≫ U.ι ≫ f = 𝟙 _ := by
  let x := Classical.arbitrary S
  have hX := isRegular_of_smooth f inferInstance hS
  have := (isRegular_iff_regular_stalks _).mp hX |>.1
  have := isNormal_of_isRegular _ hX
  obtain ⟨U, hx, hc, hi⟩ := IsNormal.exists_clopen_integral_nhd (σ x)
  have hr : Set.range σ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (isPreconnected_range σ.continuous).subset_isClopen ⟨hc, U.isOpen⟩
      ⟨_, ⟨x, rfl⟩, hx⟩
  let s := IsOpenImmersion.lift U.ι σ hr
  have hs : s ≫ U.ι = σ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, IsClosedImmersion.of_isPreimmersion _ ?_, hi, s, hs, ?_⟩
  · rwa [Scheme.Opens.range_ι]
  · rw [← Category.assoc, hs, hσ]

end AlgebraicGeometry
