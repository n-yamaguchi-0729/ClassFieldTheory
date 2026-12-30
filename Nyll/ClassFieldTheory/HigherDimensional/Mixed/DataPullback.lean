/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CoveringData
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalizedClosure
import Nyll.SchemeTheory.Morphisms.CurveQuasiFinite

/-! # Pullback of covering data, including contracted curves -/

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

section Test

variable [IsIntegral T] (m : CurveModel T) (i : T ⟶ X)
    [LocallyOfFiniteType i] [QuasiCompact i] (y : Spec (.of L) ⟶ T)

include m h in
/-- On an arbitrary test curve the subgroup is the inverse image from the
normalized image curve or from the residue field of a closed point. -/
theorem test_cases :
    (∃ (C : ClosedCurve p) (j : T ⟶ C.normalized),
      IsDominant j ∧ LocallyOfFiniteType j ∧ j ≫ C.inclusion = i ∧
      ∀ s : fiber (y ≫ j) ≅ fiber C.model.generic,
        (D.pull i).Fits (coverSubgroup (h.curve C) j y s)) ∨
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (x : Spec (.of E) ⟶ X)
      (j : T ⟶ Spec (.of E)), j ≫ x = i ∧
      ∀ s : fiber (y ≫ j) ≅ fiber (ξ₀ E),
        (D.pull i).Fits (coverSubgroup (SplittingRule.HasPoints.atPoint h.points x) j y s) := by
  by_cases hc : IsClosed ({i (genericPoint T)} : Set X)
  · right
    let x : closedPoints X := ⟨_, hc⟩
    have := p.arithmetic_finite_residueField x
    obtain ⟨j, (he : j ≫ X.fromSpecResidueField x.val = i)⟩ :=
      i.exists_factor_residue_of_closed_generic hc
    refine ⟨X.residueField x.val, inferInstance, inferInstance, X.fromSpecResidueField x.val,
      j, he, fun s => ?_⟩
    rw [← he, ← SplittingRule.pull_comp]
    exact SplittingRule.Fits.pull (SplittingRule.HasPoints.fits h.points _) j y s
  left
  have := (i ≫ p).arithmetic_noetherian
  have := m.jacobson
  have := p.arithmetic_jacobson
  have := locallyQuasiFinite_of_dim_le_one i m.dimension.le hc
  obtain ⟨C, j, hd, hl, he⟩ := exists_normalized_closure m p i
  refine ⟨C, j, hd, hl, he, fun s => ?_⟩
  rw [← he, ← SplittingRule.pull_comp]
  exact SplittingRule.Fits.pull (h.fits_curve C) j y s

include m h in
theorem test : (D.pull i).Effective y := by
  rcases h.test_cases m i y with ⟨C, j, _, _, _, he⟩ | ⟨E, _, _, x, j, _, he⟩
  · exact ⟨_, he (nonempty_fiber_iso (y ≫ j) C.model.generic).some⟩
  · exact ⟨_, he (nonempty_fiber_iso (y ≫ j) (ξ₀ E)).some⟩

end Test

include h in
theorem pull (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [QuasiCompact q] [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i] :
    IsCoveringDatum q (D.pull i) := by
  have := q.arithmetic_noetherian
  refine ⟨SplittingRule.HasPoints.pull h.points i, fun C => ?_⟩
  rw [SplittingRule.pull_comp]
  exact h.test C.model (C.inclusion ≫ i) _

end IsCoveringDatum

namespace CoveringData

variable (A : CoveringData p) (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i]

/-- Pullback along morphisms of arithmetic schemes. -/
def pull : CoveringData q := (A.isDatum.pull q i).data

@[simp]
theorem rule_pull : (A.pull q i).points.rule = A.points.rule.pull i :=
  SplittingRule.HasPoints.rule_assignment (A.isDatum.pull q i).points

theorem point_pull {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ Y) :
    (A.pull q i).points.point x = A.points.point (x ≫ i) :=
  A.points.atPoint_rule (x ≫ i)

@[simp]
theorem pull_id : A.pull p (𝟙 X) = A := by
  apply (coveringDataEquiv p).injective
  apply Subtype.ext
  exact (A.rule_pull p (𝟙 X)).trans A.points.rule.pull_id

theorem pull_comp (r : T ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r]
    [QuasiCompact r] [IsSeparated r] (j : T ⟶ Y) [LocallyOfFiniteType j] :
    (A.pull q i).pull r j = A.pull r (j ≫ i) := by
  apply (coveringDataEquiv r).injective
  apply Subtype.ext
  change ((A.pull q i).pull r j).points.rule = (A.pull r (j ≫ i)).points.rule
  rw [rule_pull, rule_pull, rule_pull, SplittingRule.pull_comp]

end CoveringData

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
