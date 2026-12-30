/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataPullback
public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryRule

/-! # Abelian covering data and their primary parts -/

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

/-- Abelianity is tested only on the normalized closed curves. -/
structure AbelianDatum (D : SplittingRule X) : Prop extends IsCoveringDatum p D where
  /-- Every curve quotient is abelian. -/
  comm : ∀ C : ClosedCurve p,
    IsMulCommutative (π₁ᵉᵗ(C.model.generic) ⧸ (toIsCoveringDatum.curve C).toSubgroup)

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

/-- The subgroup formulation of the abelian hypothesis in Theorem 5.1. -/
def CoveringData.IsAbelian (A : CoveringData p) : Prop :=
  ∀ C : ClosedCurve p, IsMulCommutative (π₁ᵉᵗ(C.model.generic) ⧸ (A.curve C).toSubgroup)

namespace AbelianDatum

omit [LocallyOfFiniteType p] in
theorem of_tests (hp : D.HasPoints) (hc : ∀ C : ClosedCurve p,
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(C.model.generic), (D.pull C.inclusion).Fits N ∧
      IsMulCommutative (π₁ᵉᵗ(C.model.generic) ⧸ N.toSubgroup)) :
    AbelianDatum p D := by
  let h : IsCoveringDatum p D := ⟨hp, fun C => ⟨_, (hc C).choose_spec.1⟩⟩
  refine ⟨h, fun C => ?_⟩
  have he : h.curve C = (hc C).choose :=
    SplittingRule.Fits.unique (h.fits_curve C)
      (dense_fieldFrobeniusElements_normal C.base C.model.generic) (hc C).choose_spec.1
  rw [he]
  exact (hc C).choose_spec.2

omit [LocallyOfFiniteType p] in
theorem of_realization [IsIntegral X] {z : Spec (.of Ω) ⟶ X}
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (hn : D.Fits N)
    (ha : IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup)) : AbelianDatum p D := by
  apply of_tests (SplittingRule.Fits.hasPoints hn)
  intro C
  let s := (nonempty_fiber_iso (C.model.generic ≫ C.inclusion) z).some
  exact ⟨_, SplittingRule.Fits.pull hn C.inclusion _ s, abelian_coverSubgroup _ _ _ ha⟩

variable (h : AbelianDatum p D)

include h in
/-- The subgroup on an arbitrary regular curve mapping to X also
has abelian quotient, including when the image is a single point. -/
theorem abelian_test [IsIntegral T] (m : CurveModel T) (i : T ⟶ X)
    [LocallyOfFiniteType i] [QuasiCompact i] (y : Spec (.of L) ⟶ T) :
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(y), (D.pull i).Fits N ∧
      IsMulCommutative (π₁ᵉᵗ(y) ⧸ N.toSubgroup) := by
  rcases h.test_cases m i y with ⟨C, j, _, _, _, he⟩ | ⟨E, _, _, x, j, _, he⟩
  · let s := (nonempty_fiber_iso (y ≫ j) C.model.generic).some
    exact ⟨_, he s, abelian_coverSubgroup j y s (h.comm C)⟩
  · let s := (nonempty_fiber_iso (y ≫ j) (ξ₀ E)).some
    have := cyclic_point_quotient (SplittingRule.HasPoints.atPoint h.points x)
    exact ⟨_, he s, abelian_coverSubgroup j y s inferInstance⟩

include h in
theorem pull (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [QuasiCompact q] [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i] :
    AbelianDatum q (D.pull i) := by
  have := q.arithmetic_noetherian
  apply of_tests (SplittingRule.HasPoints.pull h.points i)
  intro C
  rw [SplittingRule.pull_comp]
  exact h.abelian_test C.model (C.inclusion ≫ i) _

include h in
omit [LocallyOfFiniteType p] in
theorem primary {ℓ : ℕ} (hℓ : ℓ.Prime) : AbelianDatum p (D.primary ℓ) := by
  apply of_tests (SplittingRule.HasPoints.primary h.points hℓ)
  intro C
  rw [SplittingRule.primary_pull]
  exact ⟨_, SplittingRule.Fits.primary (h.fits_curve C) (h.comm C) hℓ,
    primaryKernel_abelian _ _ _⟩

end AbelianDatum

omit [LocallyOfFiniteType p] in
theorem CoveringData.isAbelian_iff (A : CoveringData p) :
    A.IsAbelian ↔ AbelianDatum p A.points.rule := by
  refine ⟨fun h => AbelianDatum.of_tests A.points.hasPoints
    (fun C => ⟨_, A.fits_curve C, h C⟩), fun h C => ?_⟩
  exact abelian_quotient_mono (SplittingRule.Fits.unique (A.fits_curve C)
    (dense_fieldFrobeniusElements_normal C.base _) (h.fits_curve C)).ge (h.comm C)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
