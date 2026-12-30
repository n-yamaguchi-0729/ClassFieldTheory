/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.SchemeTheory.Divisors.SubschemeStalk
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic

/-! # Local equations of sections as uniformizers on the fibres -/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X D : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (σ : S ⟶ X) (hs : σ ≫ f = 𝟙 _)

include hs in
/-- A single regular function near a marked point generates the ideal
of the section at all points of its domain. -/
theorem exists_section_equation (s : S) :
    ∃ (U : X.Opens) (t : Γ(X, U)), σ s ∈ U ∧ IsRegular t ∧
      ∀ (x : X) (hx : x ∈ U), σ.ker.stalkIdeal x =
        Ideal.span {X.presheaf.germ U x hx t} := by
  obtain ⟨U, hx, t, hr, ht⟩ :=
    (isInvertible_ker_of_comp_eq_id σ hs).isEffectiveCartier (σ s)
  refine ⟨U, t, hx, hr, fun x h => ?_⟩
  rw [σ.ker.stalkIdeal_eq_map_ideal x U h, ht, Ideal.map_span, Set.image_singleton]

/-- On a field-valued fibre, the ideal of the section becomes the
maximal ideal of the corresponding rational point. -/
theorem section_ideal_on_fibre {K : Type u} [Field K]
    {w : Spec (.of K) ⟶ S} {b : D ⟶ X} {t : Spec (.of K) ⟶ D}
    [IsClosedImmersion σ] (sq : IsPullback t w b σ) (z : Spec (.of K)) :
    (σ.ker.stalkIdeal (b (t z))).map (b.stalkMap (t z)).hom =
      IsLocalRing.maximalIdeal (D.presheaf.stalk (t z)) := by
  have : IsClosedImmersion t := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) sq.flip inferInstance
  have hk : σ.ker.comap b = t.ker := by
    rw [← IdealSheafData.ker_fst_of_isClosedImmersion,
      ← ker_comp_of_isIso sq.isoPullback.hom (pullback.fst b σ), sq.isoPullback_hom_fst]
  rw [← IdealSheafData.stalkIdeal_comap, hk, ← ker_stalkMap_eq_stalkIdeal]
  let := (isField_stalk_of_isMax (X := Spec (.of K)) (x := z)
    (fun _ _ => le_of_subsingleton)).toField
  exact IsLocalRing.ker_eq_maximalIdeal _ (t.stalkMap_surjective z)

omit [SmoothOfRelativeDimension 1 f] in
include hs in
/-- At a point of the fibre over the marked section, every equation
of that section generates the maximal ideal in the fibre. -/
theorem section_parameter_on_fibre {K : Type u} [Field K]
    {w : Spec (.of K) ⟶ S} {b : D ⟶ X} {q : D ⟶ Spec (.of K)}
    (sq : IsPullback b q f w) {x : D} (hx : b x ∈ Set.range σ)
    {t : X.presheaf.stalk (b x)} (ht : σ.ker.stalkIdeal (b x) = Ideal.span {t}) :
    IsLocalRing.maximalIdeal (D.presheaf.stalk x) = Ideal.span {b.stalkMap x t} := by
  have : IsClosedImmersion (σ ≫ f) := by rw [hs]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ f
  let a := sq.lift (w ≫ σ) (𝟙 _) (by rw [Category.assoc, hs, Category.id_comp, Category.comp_id])
  have ha : a ≫ b = w ≫ σ := sq.lift_fst _ _ _
  have hq : a ≫ q = 𝟙 _ := sq.lift_snd _ _ _
  have hp : IsPullback w (a ≫ q) (σ ≫ f) w := by
    rw [hq, hs]
    exact .id_vert w
  have hp' := hp.of_bot ha.symm sq
  obtain ⟨s, hs'⟩ := hx
  obtain ⟨z, _, rfl⟩ := Scheme.exists_preimage_of_isPullback hp' s x hs'
  rw [← section_ideal_on_fibre σ hp'.flip z, ht, Ideal.map_span, Set.image_singleton]

end AlgebraicGeometry.Scheme.Hom
