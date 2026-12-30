/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEffectivity
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes

/-! # Effective descent along arbitrary étale neighbourhoods -/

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

theorem exists_trivializing_cover [IsIntegral X] [IsNormal X]
    (h : D.Realizable) : ∃ (B : Scheme.{u}) (i : B ⟶ X), IsIntegral B ∧ IsFiniteEtale i ∧
      (D.pull i).Trivial := by
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨N, hn⟩ := h _ z
  obtain ⟨W, hW, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber z) N
  have := connectedSpace_left_of_isConnected W
  refine ⟨W.left, W.hom, (normal_cover W).1, W.prop, ?_⟩
  intro E _ _ x
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z (x ≫ W.hom)
  apply (hn (x ≫ W.hom) hg).mp
  change g ∈ (N : Subgroup π₁ᵉᵗ(z))
  rw [← hw]
  exact (hg.mem_stabilizer_iff_lift W w).mpr ⟨x, rfl⟩

theorem IsCoveringDatum.of_realizable_pull [IsIntegral X] [IsIntegral Y]
    (h : IsCoveringDatum p D) (hX : IsRegular X) (i : Y ⟶ X) [Etale i]
    (he : (D.pull i).Realizable) : D.Realizable := by
  have := isNormal_of_isRegular Y (isRegular_of_smooth i inferInstance hX)
  have := (i ≫ p).arithmetic_locallyNoetherian
  obtain ⟨B, a, _, _, ht⟩ := exists_trivializing_cover he
  rw [SplittingRule.pull_comp] at ht
  exact h.realizable_of_etale hX (a ≫ i) ht

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
