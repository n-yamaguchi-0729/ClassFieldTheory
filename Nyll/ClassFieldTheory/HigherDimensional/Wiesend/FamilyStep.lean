/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyPrimary
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimaryCorrespondence
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # The induction step for a family of proper curves -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S : Scheme.{u}}
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- Interpolation on a smooth source can be tested on its own class group. -/
theorem interpolates_of_mapClasses
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r] [IsIntegral S]
    (i : S ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = r)
    (ht : IsAddTorsion T) (θ : Classes p →+ T) (hc : Continuous θ)
    (h : EtaleTrivial r (θ.comp (mapClasses r p i hi))) : Interpolates p θ i := by
  have he := interpolates_of_etaleTrivial r ht (θ.comp (mapClasses r p i hi))
    (hc.comp (continuous_mapClasses _ _ _ _)) h
  intro Ω _ _ y
  obtain ⟨ψ, hψ, heψ⟩ := he Ω y
  refine ⟨ψ, hψ, ?_⟩
  intro F _ _ a
  rw [heψ, Category.comp_id, AddMonoidHom.comp_apply, mapClasses_fieldClass]

variable [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)

include hs in
/-- Killing the values on the section by changing the base is enough.
The exponent bound on the remaining character comes from the family. -/
theorem etaleTrivial_of_interpolated_section (ht : IsAddTorsion T)
    (θ : Classes (f ≫ r) →+ T) (hc : Continuous θ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (h : Interpolates (f ≫ r) θ s) : EtaleTrivial (f ≫ r) θ := by
  obtain ⟨W, hW, he⟩ := h.exists_cover
  have := connectedSpace_left_of_isConnected W
  let b : W.left ⟶ S := W.hom
  have : IsFiniteEtale b := W.prop
  have := isIntegral_of_smooth_of_preconnectedSpace (b ≫ r)
  obtain ⟨t, ψ, ht', hψ, hr, hv, he'⟩ :=
    exists_section_restriction r f θ hc b (b ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
      (by
        intro F _ _ a
        rw [← Category.assoc]
        exact (he (a ≫ b)).mpr ⟨a, rfl⟩)
  have hp' (a) : ∃ m : ℕ, ℓ ^ m • ψ a = 0 := by
    obtain ⟨c, hy⟩ := hr a
    rw [hy]
    exact hp c
  exact he' (etaleTrivial_of_primary_on_family (b ≫ r) (Limits.pullback.fst b f)
    t ht' ht ψ hψ hv hℓ hp')

include hs in
/-- The primary trivialization property passes from the base to any
smooth proper geometrically connected curve family with section. -/
theorem primaryTrivial_of_section (h : PrimaryTrivial r) : PrimaryTrivial (f ≫ r) := by
  intro ℓ hℓ θ hp hc
  let : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  have hi : s ≫ f ≫ r = r := by rw [← Category.assoc, hs, Category.id_comp]
  have : LocallyOfFiniteType (s ≫ f) := by rw [hs]; infer_instance
  have := locallyOfFiniteType_of_comp s f
  apply etaleTrivial_of_interpolated_section r f s hs isAddTorsion_rationalCircle θ hc hℓ hp
  apply interpolates_of_mapClasses (f ≫ r) r s hi isAddTorsion_rationalCircle θ hc
  exact h ℓ hℓ _ (fun a => hp (mapClasses r (f ≫ r) s hi a))
    (hc.comp (continuous_mapClasses _ _ _ _))

end HigherDimensionalClassFieldTheory.Wiesend
