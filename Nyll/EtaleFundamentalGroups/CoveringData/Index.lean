/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PointRule

/-! # Index of an inverse image of a covering subgroup -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [Field L] [Field E] [Finite E]

variable [IsIntegral Y] {z : Spec (.of Ω) ⟶ X}
    (N : OpenNormalSubgroup π₁ᵉᵗ(z)) (i : Y ⟶ X)
    (w : Spec (.of L) ⟶ Y) (s : fiber (w ≫ i) ≅ fiber z)

/-- Pulling back a normal cover cannot increase the order of its monodromy. -/
theorem index_coverSubgroup_le :
    (coverSubgroup N i w s).toSubgroup.index ≤ N.toSubgroup.index := by
  change (N.toSubgroup.comap (pullbackQuotient (ContinuousMonoidHom.id _) i w s).toMonoidHom).index
    ≤ _
  rw [Subgroup.index_comap]
  apply Nat.le_of_dvd
  · rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  exact Subgroup.relIndex_dvd_index_of_normal _ _

/-- If monodromy surjects, the order of the quotient is unchanged. -/
theorem index_coverSubgroup_of_surjective (h : Function.Surjective (fundamentalGroupHom i w)) :
    (coverSubgroup N i w s).toSubgroup.index = N.toSubgroup.index := by
  change (N.toSubgroup.comap (pullbackQuotient (ContinuousMonoidHom.id _) i w s).toMonoidHom).index
    = _
  exact Subgroup.index_comap_of_surjective _ (s.conjAut.surjective.comp h)

end AlgebraicGeometry.FiniteEtale
