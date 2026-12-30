/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataPullback
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Effective

/-! # Passage to the geometric formulation of covering data -/

@[expose] public section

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

variable (h : IsCoveringDatum p D)
    {k : Type u} [Field k] (c : X ⟶ Spec (.of k))

include h c in
/-- A smooth curve finite over a variety is an admissible test, even
when its morphism to the variety is not an immersion. -/
theorem vertical_test [IsIntegral T] (i : T ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ c)] (w : Spec (.of L) ⟶ T) :
    (D.pull i).Effective w := by
  have := Smooth.isNormalIntegral_of_isIntegral (i ≫ c)
  have := IsNormalIntegral.isNormal T
  have hd : topologicalKrullDim T = 1 := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension (i ≫ c) 1
  exact h.test (exists_curveModel (i ≫ p) hd).some i w

/-- The geometric presentation on all smooth curves finite over the variety,
using subgroups of absolute Galois groups at points. -/
def vertical : CoveringDatum c where
  point x := SplittingRule.HasPoints.absolute h.points x
  curve {_} _ i _ _ {_} _ _ w := (h.vertical_test c i w).choose
  compat {_} _ i _ _ {_} _ _ w {_} _ _ x s :=
    SplittingRule.HasPoints.absolute_compat h.points i (h.vertical_test c i w).choose_spec x s

theorem vertical_splits {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) :
    splitsAt ((h.vertical c).point x) ↔ D.splits x := by
  have ht := SplittingRule.Fits.splits_iff (SplittingRule.HasPoints.fits h.points x) (𝟙 _)
    (eqToIso (by rw [Category.comp_id]))
  rw [SplittingRule.pull_splits, Category.id_comp] at ht
  exact ht.symm

variable [Finite k] [QuasiCompact c] [IsSeparated c]

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X} (N : OpenNormalSubgroup π₁ᵉᵗ(z))

/-- Exactly the same normal subgroups realize the two presentations. -/
theorem vertical_realizes_iff : (h.vertical c).Realizes N ↔ D.Fits N := by
  rw [CoveringDatum.realizes_iff_points]
  constructor
  · intro ha E _ _ x g hg
    exact (hg.mem_iff_splitsAt N (ha x)).trans (h.vertical_splits c x)
  · intro hn E _ _ x s
    have ht : (D.pull (𝟙 X)).Fits N := by rw [SplittingRule.pull_id]; exact hn
    have he := SplittingRule.HasPoints.absolute_compat h.points (𝟙 X) ht x s
    rw [Category.comp_id] at he
    exact he

include h c in
/-- Finite étale trivialization implies effectivity in positive dimension
over a finite field. -/
theorem effective_of_killed_vertical [Smooth c] (hd : 0 < topologicalKrullDim X)
    (hn : D.KilledBy N) : ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧ D.Fits M := by
  have ht : (h.vertical c).TrivializedBy N := by
    apply (h.vertical c).trivializedBy_of_splitting
    intro F _ _ x g hx hg
    exact (h.vertical_splits c x).mpr (hn x hx hg)
  obtain ⟨M, hm, he⟩ := CoveringDatum.TrivializedBy.exists_realization ht hd
  exact ⟨M, hm, (h.vertical_realizes_iff c M).mp he⟩

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
