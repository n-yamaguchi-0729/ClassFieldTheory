/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacterCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenInterpolation
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormIndex
import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters
import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Effectivity from an étale trivialization on an arbitrary nonempty open -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T}

/-- Triviality on the field points of some nonempty integral étale neighborhood.
The neighborhood can be confined to any open, and need not be finite. -/
def EtaleTrivial (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p]
    (φ : Classes p →+ T) : Prop :=
  ∃ (Z : Scheme.{u}) (b : Z ⟶ X), IsIntegral Z ∧ Etale b ∧
    ∀ {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ Z),
      φ (fieldClass p (a ≫ b)) = 0

variable [TopologicalSpace T] [DiscreteTopology T]

/-- The vanishing locus on field points is exactly the splitting locus
of a single Galois cover, even if the target group is infinite. -/
theorem Interpolates.exists_cover [IsIntegral Y] {i : Y ⟶ X} (h : Interpolates p φ i) :
    ∃ W : FiniteEtale Y, IsGalois W ∧
      ∀ {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ Y),
        φ (fieldClass p (a ≫ i)) = 0 ↔ ∃ b : Spec (.of F) ⟶ W.left, b ≫ W.hom = a := by
  let z := Y.algClosedPointHom (Classical.arbitrary Y)
  obtain ⟨ψ, hc, he⟩ := h _ z
  let u : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative T :=
    ⟨ψ.toMultiplicativeRight, hc⟩
  let χ := u.comp (TopologicalAbelianization.mkₜ _)
  let N := ProCGroups.ProC.OpenNormalSubgroup.ker χ
  obtain ⟨W, hW, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber z) N
  refine ⟨W, hW, ?_⟩
  intro F _ _ a
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z a
  rw [← he, ← hg.abelian]
  change g ∈ (N : Subgroup π₁ᵉᵗ(z)) ↔ _
  rw [← hw]
  exact hg.mem_stabilizer_iff_lift W w

variable [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p]

theorem Interpolates.etaleTrivial {φ : Classes p →+ T} (h : Interpolates p φ (𝟙 X)) :
    EtaleTrivial p φ := by
  obtain ⟨W, hW, he⟩ := h.exists_cover
  have := connectedSpace_left_of_isConnected W
  let b : W.left ⟶ X := W.hom
  have : IsFiniteEtale b := W.prop
  refine ⟨W.left, b, isIntegral_of_smooth_of_preconnectedSpace (b ≫ p), inferInstance, ?_⟩
  intro F _ _ x
  simpa only [Category.comp_id] using (he (x ≫ b)).mpr ⟨x, rfl⟩

variable [QuasiCompact p] (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

include ht hφ in
/-- The character form of Kerz–Schmidt 3.7 over finite fields. The
trivializing étale map is allowed to miss the whole boundary. -/
theorem interpolates_of_etaleTrivial (h : EtaleTrivial p φ) : Interpolates p φ (𝟙 X) := by
  by_cases hd : 0 < topologicalKrullDim X
  · obtain ⟨Y, b, _, _, hb⟩ := h
    have := LocallyOfFiniteType.isLocallyNoetherian p
    obtain ⟨U, hu, -, Z, d, j, _, _, _, _, _, hj⟩ := exists_affine_open_finiteEtale b
    have : Nonempty U.toScheme := hu.to_subtype
    have := isIntegral_of_isOpenImmersion U.ι
    have hdU : 0 < topologicalKrullDim U.toScheme := by
      obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
      have : SmoothOfRelativeDimension n (U.ι ≫ p) := by
        simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n U.ι p
      rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension p n] at hd
      rwa [topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ p) n]
    have : Smooth (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
    have : IsSeparated (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
    apply interpolates_of_open p φ (𝟙 X) ht hφ U
    rw [Category.comp_id]
    intro Ω _ _ y
    have : IsFiniteEtale d := ⟨⟩
    have : ConnectedSpace (FiniteEtale.mk d).left := inferInstanceAs (ConnectedSpace Z)
    refine exists_matches_of_lifts p ht φ hφ (U.ι ≫ p) U.ι rfl y hdU (FiniteEtale.mk d) ?_
    intro F _ _ a
    let a' : Spec (.of F) ⟶ Z := a
    change φ (fieldClass p (a' ≫ d ≫ U.ι)) = 0
    rw [← hj, ← Category.assoc, hb]
  · have hp := projective_of_nonpositive_dim p (le_of_not_gt hd)
    have := isProper_of_isProjectiveMorphism p hp
    let z := X.algClosedPointHom (Classical.arbitrary X)
    exact (projective_geometricSequence p z hp).openCorrespondence.interpolates ht φ hφ

end HigherDimensionalClassFieldTheory.Wiesend
