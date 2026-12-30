/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CharacterCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenInterpolation
import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters
import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
import Nyll.SchemeTheory.Morphisms.ArithmeticRegular
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity

/-! # Effectivity from an étale trivialization on an arbitrary nonempty open -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p]
    [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T}

/-- Triviality on the field points of some nonempty integral étale neighborhood.
The neighborhood can be confined to any open, and need not be finite. -/
def EtaleTrivial (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    [IsSeparated p] [QuasiCompact p]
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

variable [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]

theorem Interpolates.etaleTrivial [IsNormal X] {φ : Classes p →+ T} (h : Interpolates p φ (𝟙 X)) :
    EtaleTrivial p φ := by
  obtain ⟨W, hW, he⟩ := h.exists_cover
  have := connectedSpace_left_of_isConnected W
  let b : W.left ⟶ X := W.hom
  have : IsFiniteEtale b := W.prop
  refine ⟨W.left, b, (normal_cover W).1, inferInstance, ?_⟩
  intro F _ _ x
  simpa only [Category.comp_id] using (he (x ≫ b)).mpr ⟨x, rfl⟩

variable [IsDominant p] (hX : IsRegular X) (φ : Classes p →+ T) (hφ : Continuous φ)

include hX hφ in
/-- The character form of Kerz–Schmidt 3.7 over the integers. The
trivializing étale map is allowed to miss the whole boundary. -/
theorem interpolates_of_etaleTrivial (h : EtaleTrivial p φ) : Interpolates p φ (𝟙 X) := by
  obtain ⟨Y, b, _, _, hb⟩ := h
  have := p.arithmetic_noetherian
  obtain ⟨U, hu, ha, Z, d, j, _, _, _, _, _, hj⟩ := exists_affine_open_finiteEtale b
  have : Nonempty U.toScheme := hu.to_subtype
  have : IsAffine U.toScheme := ha
  have := isIntegral_of_isOpenImmersion U.ι
  have := isNormal_of_isRegular _ (hX.restrict U)
  have := Scheme.Hom.isDominant_of_isOpenImmersion U.ι
  have : IsDominant (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
  have : IsSeparated (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
  apply interpolates_of_open p φ (𝟙 X) hφ hX U
  rw [Category.comp_id]
  intro Ω _ _ y
  have : IsFiniteEtale d := ⟨⟩
  have : ConnectedSpace (FiniteEtale.mk d).left := inferInstanceAs (ConnectedSpace Z)
  have hr := (U.ι ≫ p).arithmetic_regular_iff.mp (hX.restrict U)
  refine exists_matches_of_lifts p φ hφ (U.ι ≫ p) U.ι hr y (FiniteEtale.mk d) ?_
  intro F _ _ a
  let a' : Spec (.of F) ⟶ Z := a
  change φ (fieldClass p (a' ≫ d ≫ U.ι)) = 0
  rw [← hj, ← Category.assoc, hb]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
