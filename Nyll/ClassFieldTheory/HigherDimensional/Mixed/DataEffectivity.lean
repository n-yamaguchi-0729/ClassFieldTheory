/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGluing
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataTrivialization
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity

/-! # Kerz–Schmidt 3.7. Descent of a trivialized covering datum -/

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

namespace IsCoveringDatum

variable [IsIntegral X] (h : IsCoveringDatum p D) (hX : IsRegular X)

private theorem integral_preimage (S : X.Opens) [IsIntegral S.toScheme] (V : X.Opens)
    (hV : V ≠ ⊥) : IsIntegral (S.ι ⁻¹ᵁ V).toScheme := by
  obtain ⟨y, hy⟩ := ((V.isOpen.dense (V.ne_bot_iff_nonempty.mp hV)).preimage S.ι.isOpenMap).nonempty
  have : Nonempty (S.ι ⁻¹ᵁ V).toScheme := ⟨⟨y, hy⟩⟩
  exact isIntegral_of_isOpenImmersion (S.ι ⁻¹ᵁ V).ι

include h hX in
/-- Effectivity is Zariski local on a regular integral scheme. -/
theorem realizable_of_affine
    (ha : ∀ S : X.Opens, IsAffineOpen S → ∀ [IsIntegral S.toScheme],
      (D.pull S.ι).Realizable) : D.Realizable := by
  have := p.arithmetic_noetherian
  let P (S : X.Opens) := ∀ [IsIntegral S.toScheme], (D.pull S.ι).Realizable
  have ht : P ⊤ := by
    refine compact_open_induction_on (P := P) _ isCompact_univ ?_ ?_
    · intro h
      exact ((Classical.arbitrary (⊥ : X.Opens).toScheme).property : False).elim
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
    refine (h.pull (R.ι ≫ p) R.ι).realizable_of_sup_eq_top (hX.restrict R)
      (R.ι ⁻¹ᵁ S) (R.ι ⁻¹ᵁ V.val) ?_ ?_ ?_
    · apply top_unique
      exact fun y _ => y.property
    · rw [SplittingRule.pull_comp]
      apply SplittingRule.Realizable.restrict ih
      exact Set.range_subset_iff.mpr fun y => y.property
    · rw [SplittingRule.pull_comp]
      apply SplittingRule.Realizable.restrict (ha V.val V.property)
      exact Set.range_subset_iff.mpr fun y => y.property
  have : IsIntegral (⊤ : X.Opens).toScheme := IsIntegral.of_isIso X.topIso.inv
  have e := SplittingRule.Realizable.pull ht X.topIso.inv
  rwa [SplittingRule.pull_comp, Scheme.toIso_inv_ι, SplittingRule.pull_id] at e

include h hX in
/-- Extend a realization from a nonempty open, allowing an arbitrary closed boundary. -/
theorem realizable_of_open (U : X.Opens) [IsIntegral U.toScheme] (he : (D.pull U.ι).Realizable) :
    D.Realizable := by
  have := p.arithmetic_noetherian
  apply h.realizable_of_affine hX
  intro S hs hS
  have : IsAffine S.toScheme := hs
  let V := S.ι ⁻¹ᵁ U
  have := integral_preimage S U
    (U.ne_bot_iff_nonempty.mpr ⟨_, (Classical.arbitrary U.toScheme).property⟩)
  let w := V.toScheme.algClosedPointHom (Classical.arbitrary V.toScheme)
  intro E _ _ z
  apply (h.pull (S.ι ≫ p) S.ι).effective_affine_of_open (hX.restrict S) z V w
  rw [SplittingRule.pull_comp]
  exact he.restrict (V.ι ≫ S.ι) (Set.range_subset_iff.mpr fun y => y.property) _ w

include h hX in
/-- Proposition 3.7. The trivialization can miss an arbitrary closed subset,
and the datum need not be abelian, bounded or tame. -/
theorem realizable_of_etale [IsIntegral Y] (i : Y ⟶ X) [Etale i]
    (ht : (D.pull i).Trivial) : D.Realizable := by
  obtain ⟨U, _, _, _, he⟩ := h.effective_on_open hX i ht
  exact h.realizable_of_open hX U fun _ _ _ w => he w

end IsCoveringDatum

namespace CoveringData

variable [IsIntegral X] (A : CoveringData p) (z : Spec (.of Ω) ⟶ X)

omit [LocallyOfFiniteType p] in
/-- The same cover computes the splitting rule on every finite extension,
not only on the original closed points. -/
theorem exists_galois_cover {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : A.Realizes N) :
    ∃ W : FiniteEtale X, IsGalois W ∧
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X),
        A.points.rule.splits x ↔ ∃ b : Spec (.of F) ⟶ W.left, b ≫ W.hom = x := by
  obtain ⟨W, hW, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber z) N
  refine ⟨W, hW, ?_⟩
  intro F _ _ x
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
  rw [← (A.realizes_iff_fits N).mp h x hg]
  change g ∈ (N : Subgroup π₁ᵉᵗ(z)) ↔ _
  rw [← hw]
  exact hg.mem_stabilizer_iff_lift W w

/-- Existence and uniqueness of a simultaneous realization are equivalent
to triviality after pullback to some integral étale neighborhood. -/
theorem existsUnique_iff_etale (hX : IsRegular X) :
    (∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), A.Realizes N) ↔
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsIntegral Y ∧ Etale i ∧
      (A.points.rule.pull i).Trivial := by
  have := isNormal_of_isRegular X hX
  constructor
  · rintro ⟨N, hn, _⟩
    obtain ⟨W, _, he⟩ := A.exists_galois_cover z hn
    have := connectedSpace_left_of_isConnected W
    refine ⟨W.left, W.hom, (normal_cover W).1, inferInstance, ?_⟩
    intro F _ _ x
    exact (he (x ≫ W.hom)).mpr ⟨x, rfl⟩
  · rintro ⟨Y, i, _, _, ht⟩
    obtain ⟨N, hn⟩ := A.isDatum.realizable_of_etale hX i ht _ z
    have he := (A.realizes_iff_fits N).mpr hn
    exact ⟨N, he, fun M hm => A.unique M N hm he⟩

end CoveringData

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
