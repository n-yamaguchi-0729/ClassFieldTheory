/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalPrimary
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestFamily
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Interpolating vertically unramified characters along a section -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {k : Type u} [Field k] [Finite k] {X S A Y Z : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T)

include hs ht in
/-- On an open family, one needs only the unramifiedness of
the fibre restrictions to pass from the section to the total space. -/
theorem etaleTrivial_of_vertical_section
    (θ : Classes (j ≫ f ≫ r) →+ T) (hc : Continuous θ)
    (hu : VerticalUnits (j ≫ f ≫ r) θ (j ≫ f))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (h : Interpolates (j ≫ f ≫ r) θ s) : EtaleTrivial (j ≫ f ≫ r) θ := by
  obtain ⟨W, hW, he⟩ := h.exists_cover
  have hC := connectedSpace_left_of_isConnected W
  have : Nonempty ↥W.left := hC.toNonempty
  let b : W.left ⟶ S := W.hom
  have : IsFiniteEtale b := W.prop
  have := isIntegral_of_smooth_of_preconnectedSpace (b ≫ r)
  obtain ⟨t, ψ, ht', hψ, hr, hv, hk, he'⟩ :=
    exists_open_section_restriction r f j θ hc b (b ≫ s)
      (by rw [Category.assoc, hs, Category.comp_id])
      (by
        intro F _ _ a
        rw [← Category.assoc a b s]
        exact (he (a ≫ b)).mpr ⟨a, rfl⟩)
  apply he'
  apply etaleTrivial_of_vertical_primary (b ≫ r) (Limits.pullback.fst b f)
    (Limits.pullback.snd j (Limits.pullback.snd b f)) t ht' ht ψ hψ (hk hu) hv hℓ
  intro a
  obtain ⟨c, hy⟩ := hr a
  rw [hy]
  exact hp c

include hs ht in
/-- Transport the vertical hypothesis through a square over an arbitrary base. -/
theorem interpolates_of_vertical_section [IsIntegral A]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    (g : X ⟶ Z) (i : A ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = j ≫ f ≫ r)
    (b : S ⟶ Z) (hb : i ≫ g = (j ≫ f) ≫ b)
    (θ : Classes p →+ T) (hc : Continuous θ) (hu : VerticalUnits p θ g)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (h : Interpolates p θ (s ≫ i)) : Interpolates p θ i := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  apply interpolates_of_mapClasses p (j ≫ f ≫ r) i hi ht θ hc
  exact etaleTrivial_of_vertical_section r f j s hs ht _ (hc.comp (continuous_mapClasses _ _ _ _))
    (hu.comp p θ hc (j ≫ f ≫ r) i hi (j ≫ f) b hb) hℓ (fun _ => hp _)
    ((interpolates_mapClasses_iff p θ (j ≫ f ≫ r) i hi s).mpr h)

end HigherDimensionalClassFieldTheory.Wiesend
