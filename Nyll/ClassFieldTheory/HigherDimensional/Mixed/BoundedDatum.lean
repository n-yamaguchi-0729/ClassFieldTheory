/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataPullback
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataOpen
public import Nyll.EtaleFundamentalGroups.CoveringData.Index

/-! # Bounded nonabelian covering data -/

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

/-- A working bound, including the point quotients. This is stable even
under pullback along maps contracting a curve. -/
structure BoundedDatum (D : SplittingRule X) (n : ℕ) : Prop extends IsCoveringDatum p D where
  /-- Order of every curve quotient. -/
  curve_le : ∀ C : ClosedCurve p, (toIsCoveringDatum.curve C).toSubgroup.index ≤ n
  /-- Order at every point, including its finite extensions. -/
  point_le : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X),
    (SplittingRule.HasPoints.atPoint toIsCoveringDatum.points x).toSubgroup.index ≤ n

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

/-- Boundedness in the sense of Kerz–Schmidt §3 only tests the curves. -/
def CoveringData.IsBounded (A : CoveringData p) : Prop :=
  ∃ n : ℕ, ∀ C : ClosedCurve p, (A.curve C).toSubgroup.index ≤ n

namespace BoundedDatum

variable {n : ℕ} (h : BoundedDatum p D n)

include h in
/-- Test on an arbitrary curve, even one whose image is a point. -/
theorem bounded_test [IsIntegral T] (m : CurveModel T) (i : T ⟶ X)
    [LocallyOfFiniteType i] [QuasiCompact i] (y : Spec (.of L) ⟶ T) :
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(y), (D.pull i).Fits N ∧ N.toSubgroup.index ≤ n := by
  rcases h.test_cases m i y with ⟨C, j, _, _, _, he⟩ | ⟨E, _, _, x, j, _, he⟩
  · let s := (nonempty_fiber_iso (y ≫ j) C.model.generic).some
    exact ⟨_, he s, (index_coverSubgroup_le _ j y s).trans (h.curve_le C)⟩
  · let s := (nonempty_fiber_iso (y ≫ j) (ξ₀ E)).some
    exact ⟨_, he s, (index_coverSubgroup_le _ j y s).trans (h.point_le x)⟩

include h in
theorem pull (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [QuasiCompact q] [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i] :
    BoundedDatum q (D.pull i) n := by
  have := q.arithmetic_noetherian
  let a := h.toIsCoveringDatum.pull q i
  refine ⟨a, fun C => ?_, fun {F} _ _ x => ?_⟩
  · obtain ⟨N, hN, hl⟩ := h.bounded_test C.model (C.inclusion ≫ i) C.model.generic
    rw [← SplittingRule.pull_comp] at hN
    rwa [SplittingRule.Fits.unique (a.fits_curve C)
      (dense_fieldFrobeniusElements_normal C.base _) hN]
  · have hN : ((D.pull i).pull x).Fits (SplittingRule.HasPoints.atPoint h.points (x ≫ i)) := by
      rw [SplittingRule.pull_comp]
      exact SplittingRule.HasPoints.fits h.points _
    rw [SplittingRule.Fits.unique (SplittingRule.HasPoints.fits a.points x)
      (dense_fieldFrobeniusElements_smooth (𝟙 _) (ξ₀ F)) hN]
    exact h.point_le _

end BoundedDatum

variable [IsIntegral X]

/-- On a regular integral scheme a curve bound suffices for all points.
The zero-dimensional case uses the single closed generic point. -/
theorem CoveringData.isBounded_iff (A : CoveringData p) (hX : IsRegular X) :
    A.IsBounded ↔ ∃ n, BoundedDatum p A.points.rule n := by
  have he (C : ClosedCurve p) : A.isDatum.curve C = A.curve C :=
    SplittingRule.Fits.unique (A.isDatum.fits_curve C)
      (dense_fieldFrobeniusElements_normal C.base _) (A.fits_curve C)
  constructor
  · rintro ⟨n, hn⟩
    have hg : ∃ m : ℕ, ∀ (v : closedPoints X), v.val = genericPoint X →
        letI := p.arithmetic_finite_residueField v
        (A.points.point (F := X.residueField v.val)
          (X.fromSpecResidueField v.val)).toSubgroup.index ≤ m := by
      by_cases hc : IsClosed ({genericPoint X} : Set X)
      · let w : closedPoints X := ⟨_, hc⟩
        have := p.arithmetic_finite_residueField w
        refine ⟨(A.points.point (F := X.residueField w.val)
          (X.fromSpecResidueField w.val)).toSubgroup.index, ?_⟩
        intro v hv
        obtain rfl : v = w := Subtype.ext hv
        exact le_rfl
      exact ⟨0, fun v hv => False.elim (hc (hv ▸ v.property))⟩
    obtain ⟨m, hm⟩ := hg
    refine ⟨max n m, A.isDatum, fun C => ?_, fun {F} _ _ x => ?_⟩
    · rw [he]
      exact (hn C).trans (le_max_left _ _)
    rw [A.points.atPoint_rule]
    obtain ⟨v, b, hb, _⟩ := fieldPoint_factor (p := p) x
    have := p.arithmetic_finite_residueField v
    by_cases hx : v.val = genericPoint X
    · let s := (nonempty_fiber_iso ((ξ₀ F) ≫ b) (ξ₀ (X.residueField v.val))).some
      rw [← hb, ← A.points.extend (E := X.residueField v.val) _ b s]
      exact (index_coverSubgroup_le _ _ _ _).trans ((hm v hx).trans (le_max_right _ _))
    obtain ⟨C, y, hy, _⟩ := exists_incident_meeting p v hx
      (p.arithmetic_regular_iff.mp hX v) ⊤ trivial
    let s := (nonempty_fiber_iso ((ξ₀ F) ≫ b ≫ y) C.model.generic).some
    have hxy : (b ≫ y) ≫ C.inclusion = x := by rw [Category.assoc, hy, hb]
    rw [← hxy, ← A.compat C _ s]
    exact (index_coverSubgroup_le _ _ _ _).trans ((hn C).trans (le_max_left _ _))
  rintro ⟨n, h⟩
  refine ⟨n, fun C => ?_⟩
  rw [← he]
  exact h.curve_le C

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
