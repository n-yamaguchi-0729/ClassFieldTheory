/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FixedInertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.DeckSpecialization
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Triviality of generic boundary inertia from curve characters -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.CartierBoundary

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y Z : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T}

/-- Passing from the restriction of a cover to a model of the cover
does not change the Frobenius test over the open. -/
theorem LiftValues.of_pullback {U : X.Opens} {j : Y ⟶ X} {s : Y ⟶ Y} {r : Z ⟶ Z}
    {t : T} {q : Z ⟶ U} {i : Z ⟶ Y} (sq : IsPullback i q j U.ι) (hi : r ≫ i = i ≫ s)
    (he : LiftValues p φ U (q ≫ U.ι) r t) : LiftValues p φ U j s t := by
  intro F _ _ x hx n a ha h
  let b := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hb : b ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨v, hv, -⟩ := sq.exists_lift a (Spec.algebraMap F (AlgebraicClosure F) ≫ b)
    (by rw [Category.assoc, hb, ha])
  apply he x hx n v
  · rw [← sq.w, ← Category.assoc, hv, ha]
  · have := sq.mono_fst_of_mono
    apply (cancel_mono i).mp
    rw [Category.assoc, hv, h, Category.assoc, intertwine_pow i hi, ← Category.assoc, hv]

variable (p) [IsAffine X] [QuasiCompact p] [Smooth p] [IsLocallyNoetherian X]
    [TopologicalSpace T] [DiscreteTopology T] (ht : IsAddTorsion T)
    (φ : Classes p →+ T) (hφ : Continuous φ)
    (D : X.EffectiveCartierDivisor) [ConnectedSpace D.val.supportComplement]
    (W : FiniteEtale D.val.supportComplement) [IsGalois W]

include ht hφ in
/-- A Galois cover whose deck labels are detected faithfully by a
Wiesend character is unramified at every generic boundary point. -/
theorem boundaryUnramified_of_liftValues
    (he : ∀ σ : Aut W, ∃ t : T, (t = 0 → σ = 1) ∧
      LiftValues p φ D.val.supportComplement (W.hom ≫ D.val.supportComplement.ι)
        σ.asIso.hom.left t) :
    IsBoundaryUnramified D W := by
  let f : W.left ⟶ X := W.hom ≫ D.val.supportComplement.ι
  have := connectedSpace_left_of_isConnected W
  have := isIntegral_of_smooth_of_preconnectedSpace (f ≫ p)
  have := Smooth.isNormalIntegral_of_isIntegral (f ≫ p)
  have := IsNormalIntegral.isNormal W.left
  have : IsFinite f.fromNormalization := finite_boundary_normalization D W p
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  have hu : Dense (f.fromNormalization ⁻¹' (D.val.supportComplement : Set X)) := by
    have hd : DenseRange f.toNormalization := IsDominant.denseRange
    refine Dense.mono ?_ hd
    rintro _ ⟨a, rfl⟩
    change f.fromNormalization (f.toNormalization a) ∈ D.val.supportComplement
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact (W.hom a).property
  have hreg : D.IsAmbientRegularAlongSupport :=
    fun x _ => Smooth.isRegularLocalRing_stalk_over_spec p x
  intro E z hz
  obtain ⟨O, ho, hO⟩ := smooth_boundary_normalization D W p hreg E z hz
  apply eq_bot_iff.mpr
  intro σ hσ
  obtain ⟨t, h, hv⟩ := he σ
  apply h
  have hi : σ.asIso.hom.left ≫ f.toNormalization =
      f.toNormalization ≫ normalizationDeck D W σ :=
    (Scheme.Hom.toNormalization_normalizationDesc _ _ _ _).symm
  have hh : LiftValues p φ D.val.supportComplement f.fromNormalization
      (normalizationDeck D W σ) t := LiftValues.of_pullback (normalization_square D W) hi hv
  exact zero_of_smooth_fixed_point p ht φ hφ f.fromNormalization D.val.supportComplement hu
    t hh (orderOf σ) (orderOf_pos σ) (normalizationDeck_period D W σ _ (pow_orderOf_eq_one σ))
    (Scheme.Hom.normalizationDesc_comp _ _ _ _) z hσ O ho

end HigherDimensionalClassFieldTheory.Wiesend
