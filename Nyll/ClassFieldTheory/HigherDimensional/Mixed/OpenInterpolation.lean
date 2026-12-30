/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AffineInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GlueInterpolation

/-! # Extending a character from an open of a regular arithmetic scheme -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    {φ : Classes p →+ T} [IsIntegral Y] {i : Y ⟶ X}

private theorem integral_preimage (S : Y.Opens) [IsIntegral S.toScheme] (V : Y.Opens)
    (hV : V ≠ ⊥) : IsIntegral (S.ι ⁻¹ᵁ V).toScheme := by
  obtain ⟨y, hy⟩ := ((V.isOpen.dense (V.ne_bot_iff_nonempty.mp hV)).preimage S.ι.isOpenMap).nonempty
  have : Nonempty (S.ι ⁻¹ᵁ V).toScheme := ⟨⟨y, hy⟩⟩
  exact isIntegral_of_isOpenImmersion (S.ι ⁻¹ᵁ V).ι

/-- Interpolation is local on a regular integral scheme. -/
theorem interpolates_of_affine [CompactSpace Y] (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [IsSeparated q] [IsDominant q] (hY : IsRegular Y)
    (ha : ∀ S : Y.Opens, IsAffineOpen S → ∀ [IsIntegral S.toScheme],
      Interpolates p φ (S.ι ≫ i)) : Interpolates p φ i := by
  have := q.arithmetic_locallyNoetherian
  have : IsNoetherian Y := ⟨⟩
  let P (S : Y.Opens) := ∀ [IsIntegral S.toScheme], Interpolates p φ (S.ι ≫ i)
  have h : P ⊤ := by
    refine compact_open_induction_on (P := P) _ isCompact_univ ?_ ?_
    · intro h
      exact ((Classical.arbitrary (⊥ : Y.Opens).toScheme).property : False).elim
    intro S _ V ih hR
    by_cases hs : S = ⊥
    · revert hR
      rw [hs, bot_sup_eq]
      exact @ha V.val V.property
    by_cases hv : V.val = ⊥
    · revert hR
      rw [hv, sup_bot_eq]
      exact @ih
    let R := S ⊔ V.val
    have : IsIntegral S.toScheme := by
      have : Nonempty S.toScheme := Set.nonempty_coe_sort.mpr (S.ne_bot_iff_nonempty.mp hs)
      exact isIntegral_of_isOpenImmersion S.ι
    have : IsIntegral V.val.toScheme := by
      have : Nonempty V.val.toScheme := Set.nonempty_coe_sort.mpr (V.val.ne_bot_iff_nonempty.mp hv)
      exact isIntegral_of_isOpenImmersion V.val.ι
    have := integral_preimage R S hs
    have := integral_preimage R V.val hv
    have := Scheme.Hom.isDominant_of_isOpenImmersion R.ι
    refine interpolates_of_sup_eq_top (R.ι ≫ q) (hY.restrict R)
      (R.ι ⁻¹ᵁ S) (R.ι ⁻¹ᵁ V.val) ?_ ?_ ?_
    · apply top_unique
      exact fun y _ => y.property
    · rw [← Category.assoc]
      apply Interpolates.restrict ih
      exact Set.range_subset_iff.mpr fun y => y.property
    · rw [← Category.assoc]
      apply Interpolates.restrict (ha V.val V.property)
      exact Set.range_subset_iff.mpr fun y => y.property
  have : IsIntegral (⊤ : Y.Opens).toScheme := IsIntegral.of_isIso Y.topIso.inv
  have e := Interpolates.comp h Y.topIso.inv
  rwa [← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp] at e

variable (p) (φ) (hφ : Continuous φ)
    (i) [LocallyOfFiniteType i] [QuasiCompact i]
    [IsDominant (i ≫ p)] [IsSeparated (i ≫ p)]

include hφ in
/-- Extension across an arbitrary closed subset, without an assumption
on the codimensions or singularities of its components. -/
theorem interpolates_of_open (hY : IsRegular Y) (U : Y.Opens) [IsIntegral U.toScheme]
    (h : Interpolates p φ (U.ι ≫ i)) : Interpolates p φ i := by
  have := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  have := (i ≫ p).arithmetic_locallyNoetherian
  apply interpolates_of_affine (i ≫ p) hY
  intro S hs hS
  have : IsAffine S.toScheme := hs
  have := Scheme.Hom.isDominant_of_isOpenImmersion S.ι
  have : IsDominant ((S.ι ≫ i) ≫ p) := by rw [Category.assoc]; infer_instance
  have : IsSeparated ((S.ι ≫ i) ≫ p) := by rw [Category.assoc]; infer_instance
  have := integral_preimage S U
    (U.ne_bot_iff_nonempty.mpr ⟨_, (Classical.arbitrary U.toScheme).property⟩)
  apply affine_interpolation_of_open p φ hφ (S.ι ≫ i) (hY.restrict S) (S.ι ⁻¹ᵁ U)
  rw [← Category.assoc]
  apply Interpolates.restrict h
  exact Set.range_subset_iff.mpr fun y => y.property

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
