/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalSurface.Lift
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.QuadraticConstants
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedDatum
public import Nyll.EtaleFundamentalGroups.CoveringData.RuleDescent

/-! # A covering datum invisible on every normalized curve -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open Algebra.QuarticSurface

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface

attribute [local instance] Algebra.QuarticSurface.isDomain

attribute [local instance] finiteType normal

/-- Only at the vertex do we test the presence of a square root of `-1`. -/
def test : SplittingRule surface where
  splits {F} _ _ e := e (genericPoint _) = vertex → IsSquare (-1 : F)

theorem not_split : ¬test.splits origin := by
  intro ht
  obtain ⟨a, ha⟩ := ht rfl
  exact (by decide : ∀ a : ZMod 3, -1 ≠ a * a) a ha

theorem split_punctured : (test.pull punctured.ι).Trivial := by
  intro E _ _ e he
  exact (e (genericPoint _)).property he |>.elim

theorem split_curve (C : ClosedCurve base) : (test.pull C.inclusion).Trivial :=
  fun e => sqrt_on_branch C e

theorem hasPoints : test.HasPoints := by
  intro E _ _ e
  have hi {L : Type} [Field L] (b : Spec (.of L) ⟶ Spec (.of E)) :
      (b ≫ e) (genericPoint _) = e (genericPoint _) := congrArg e (Subsingleton.elim _ _)
  by_cases he : e (genericPoint _) = vertex
  · let d : surface ⟶ Spec (.of (ZMod 3)) :=
      Spec.map (CommRingCat.ofHom ((AdjoinRoot.of equation).comp
        (Polynomial.C.comp Polynomial.C)))
    have ht := quadraticConstants_effective (k := ZMod 3) (𝟙 _)
      (Spec.algebraMap (ZMod 3) (SeparableClosure (ZMod 3))) (by
        rw [Nat.card_eq_fintype_card, ZMod.card])
    obtain ⟨N, hn⟩ := ht.pull (e ≫ d) (Spec.algebraMap E (SeparableClosure E))
    refine ⟨N, ?_⟩
    intro F _ _ b g hg
    exact (hn b hg).trans ⟨fun h _ => h, fun h => h ((hi b).trans he)⟩
  · apply SplittingRule.Trivial.effective
    intro F _ _ b hb
    exact (he ((hi b).symm.trans hb)).elim

/-- The local tests satisfy all compatibility conditions in §3. -/
theorem isDatum : IsCoveringDatum base test :=
  ⟨hasPoints, fun C => SplittingRule.Trivial.effective (split_curve C) _⟩

/-- The subgroup version, with conditions at every closed point and curve. -/
def datum : CoveringData base := isDatum.data

theorem rule_datum : datum.points.rule = test :=
  SplittingRule.HasPoints.rule_assignment isDatum.points

theorem curve_eq_top (C : ClosedCurve base) : datum.curve C = ⊤ := by
  apply (SplittingRule.Fits.top_iff (datum.fits_curve C)
    (dense_fieldFrobeniusElements_normal C.base _)).mpr
  rw [rule_datum]
  exact split_curve C

theorem bounded : datum.IsBounded := by
  refine ⟨1, fun C => ?_⟩
  rw [curve_eq_top]
  exact Subgroup.index_top.le

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface
