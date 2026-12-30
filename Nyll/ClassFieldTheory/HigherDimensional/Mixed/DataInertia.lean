/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataTwist
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundaryInertia
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

/-! # Triviality of boundary inertia for arbitrary splitting data -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open EtaleFundamentalGroups.CartierBoundary

namespace IsCoveringDatum

variable [IsIntegral X] [IsAffine X] (h : IsCoveringDatum p D)

include h in
/-- A deck action with a regular fixed point has trivial period. -/
theorem period_one_of_regular_fixed_point [IsIntegral Y] [IsAffine Y]
    (j : Y ⟶ X) [LocallyOfFiniteType j] [IsDominant j]
    {U : X.Opens} (hu : genericPoint X ∈ U) {s : Y ⟶ Y} {n : ℕ}
    (he : DeckTest D U j s n) (hn : 0 < n) (hs : End.of s ^ n = 1) (hsj : s ≫ j = j)
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y)
    (hsx : x ≫ s = x) (ho : Set.range x ⊆ regularLocus Y) : n = 1 := by
  let O : Y.Opens := ⟨regularLocus Y, (j ≫ p).arithmetic_regularLocus⟩
  obtain ⟨V, hv, hle, hx, b, hb⟩ := exists_stable_affine_nhd s x hsx hn hs O ho
  have : IsAffine V.toScheme := hv
  have : Nonempty V.toScheme := ⟨⟨_, hx (Set.mem_range_self (IsLocalRing.closedPoint K))⟩⟩
  have := Scheme.Hom.isDominant_of_isOpenImmersion V.ι
  have hV : IsRegular V.toScheme := by
    apply ((V.ι ≫ j ≫ p).arithmetic_regular_iff).mpr
    exact fun y ↦ (isRegularLocalRing_stalk_iff_of_isOpenImmersion V.ι y.val).mpr
      (hle y.val.property)
  have hbj : b ≫ V.ι ≫ j = V.ι ≫ j := by rw [← Category.assoc, hb, Category.assoc, hsj]
  have hbn : End.of b ^ n = 1 := by
    apply End.ext
    apply (cancel_mono V.ι).mp
    rw [intertwine_pow V.ι hb, hs]
    simp only [End.one_asHom, Category.comp_id, Category.id_comp]
  have hr : Set.range x ⊆ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  let v := IsOpenImmersion.lift V.ι x hr
  have hvx : v ≫ V.ι = x := IsOpenImmersion.lift_fac _ _ _
  have hvb : v ≫ b = v := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hb, ← Category.assoc, hvx, hsx]
  obtain ⟨E, _, _, y, hy⟩ := exists_arithmetic_fixed_point b v hvb ((V.ι ≫ j) ≫ p)
    (by rw [← Category.assoc, hbj])
  have := isIntegral_of_isOpenImmersion V.ι
  have ht : DeckTest D U (V.ι ≫ j) b n := he.comp V.ι hb
  have h₁ := h.splits_of_fixed_point (V.ι ≫ j) hV hu ht hn hbn hbj y hy
  have h₀ := h.splits_of_fixed_point (V.ι ≫ j) hV hu ht.identity
    Nat.one_pos (by rw [pow_one]; rfl) (Category.id_comp _) y (Category.comp_id _)
  exact Nat.eq_one_of_dvd_one (h₁.mp (h₀.mpr dvd_rfl))

variable [IsLocallyNoetherian X] (hX : IsRegular X)
    (B : X.EffectiveCartierDivisor) [IsIntegral B.val.supportComplement.toScheme]
    (W : FiniteEtale B.val.supportComplement) [IsGalois W]

include h hX in
/-- On the normalization a boundary stabilizer acts trivially, including
in mixed characteristic and on the wild inertia subgroup. -/
theorem boundaryUnramified_of_deckTest
    (he : ∀ σ : Aut W, DeckTest D B.val.supportComplement (W.hom ≫ B.val.supportComplement.ι)
      σ.asIso.hom.left (orderOf σ)) :
    IsBoundaryUnramified B W := by
  let f : W.left ⟶ X := W.hom ≫ B.val.supportComplement.ι
  have := connectedSpace_left_of_isConnected W
  have : IsNormal B.val.supportComplement.toScheme :=
    isNormal_of_isRegular _ (hX.restrict B.val.supportComplement)
  obtain ⟨_, _⟩ := normal_cover W
  have : IsFinite f.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType f
      (isNagataScheme_of_locallyOfFiniteType_over_uliftInt p)
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  have := Scheme.Hom.isDominant_of_isOpenImmersion B.val.supportComplement.ι
  let g : W.left ⟶ B.val.supportComplement.toScheme := W.hom
  have : Surjective g := IsFiniteEtale.surjective g
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    change IsDominant (g ≫ B.val.supportComplement.ι)
    infer_instance
  have := IsDominant.of_comp f.toNormalization f.fromNormalization
  have hu : genericPoint X ∈ B.val.supportComplement := by
    let a : B.val.supportComplement.toScheme := Classical.arbitrary _
    exact (genericPoint_specializes a.val).mem_open B.val.supportComplement.isOpen a.property
  have hreg : B.IsAmbientRegularAlongSupport :=
    fun x _ ↦ ((isRegular_iff_regular_stalks X).mp hX).2 x
  intro E z hz
  have ho := regular_boundary_normalization B W hreg E z hz
  apply eq_bot_iff.mpr
  intro σ hσ
  apply orderOf_eq_one_iff.mp
  have hi : σ.asIso.hom.left ≫ f.toNormalization =
      f.toNormalization ≫ normalizationDeck B W σ :=
    (Scheme.Hom.toNormalization_normalizationDesc _ _ _ _).symm
  have hh : DeckTest D B.val.supportComplement f.fromNormalization
      (normalizationDeck B W σ) (orderOf σ) :=
    DeckTest.of_pullback (normalization_square B W) hi (he σ)
  exact h.period_one_of_regular_fixed_point f.fromNormalization hu hh (orderOf_pos σ)
    (normalizationDeck_period B W σ _ (pow_orderOf_eq_one σ))
    (Scheme.Hom.normalizationDesc_comp _ _ _ _) z hσ ho

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
