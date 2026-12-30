/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FixedInertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.DeckSpecialization
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

/-! # Triviality of horizontal and vertical boundary inertia -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.CartierBoundary

variable {X Y Z : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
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


variable (p) [IsIntegral X] [IsAffine X] [IsDominant p] [IsLocallyNoetherian X]
    (hX : IsRegular X) [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)
    (D : X.EffectiveCartierDivisor) [IsIntegral D.val.supportComplement.toScheme]
    (W : FiniteEtale D.val.supportComplement) [IsGalois W]

include hX hφ in
/-- Every component inertia group is trivial, even above a prime
dividing the group order. -/
theorem boundaryUnramified_of_liftValues
    (he : ∀ σ : Aut W, ∃ t : T, (t = 0 → σ = 1) ∧ orderOf σ • t = 0 ∧
      LiftValues p φ D.val.supportComplement (W.hom ≫ D.val.supportComplement.ι)
        σ.asIso.hom.left t) :
    IsBoundaryUnramified D W := by
  let f : W.left ⟶ X := W.hom ≫ D.val.supportComplement.ι
  have := connectedSpace_left_of_isConnected W
  have : IsNormal D.val.supportComplement.toScheme :=
    isNormal_of_isRegular _ (hX.restrict D.val.supportComplement)
  obtain ⟨_, _⟩ := normal_cover W
  have : IsFinite f.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType f
      (isNagataScheme_of_locallyOfFiniteType_over_uliftInt p)
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  have := Scheme.Hom.isDominant_of_isOpenImmersion D.val.supportComplement.ι
  let g : W.left ⟶ D.val.supportComplement.toScheme := W.hom
  have : Surjective g := IsFiniteEtale.surjective g
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    change IsDominant (g ≫ D.val.supportComplement.ι)
    infer_instance
  have := IsDominant.of_comp f.toNormalization f.fromNormalization
  have hu : genericPoint X ∈ D.val.supportComplement := by
    let a : D.val.supportComplement.toScheme := Classical.arbitrary _
    exact (genericPoint_specializes a.val).mem_open D.val.supportComplement.isOpen a.property
  have hreg : D.IsAmbientRegularAlongSupport :=
    fun x _ ↦ ((isRegular_iff_regular_stalks X).mp hX).2 x
  intro E z hz
  have ho := regular_boundary_normalization D W hreg E z hz
  apply eq_bot_iff.mpr
  intro σ hσ
  obtain ⟨t, h, ht, hv⟩ := he σ
  apply h
  have hi : σ.asIso.hom.left ≫ f.toNormalization =
      f.toNormalization ≫ normalizationDeck D W σ :=
    (Scheme.Hom.toNormalization_normalizationDesc _ _ _ _).symm
  have hh : LiftValues p φ D.val.supportComplement f.fromNormalization
      (normalizationDeck D W σ) t := LiftValues.of_pullback (normalization_square D W) hi hv
  exact zero_of_regular_fixed_point p φ hφ f.fromNormalization D.val.supportComplement hu
    t hh (orderOf σ) (orderOf_pos σ) (normalizationDeck_period D W σ _ (pow_orderOf_eq_one σ))
    ht (Scheme.Hom.normalizationDesc_comp _ _ _ _) z hσ ho

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
