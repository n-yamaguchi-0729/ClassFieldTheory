/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDifferential
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeLift
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericRelative

/-! # The relative coniveau differential on a finite puncture -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support) (x : closedPoints X)
    {U : X.Etale} {S : Finset (closedPoints X)} {d : ℕ}

local notation "𝓖" => relative (symbolsFunctor d) I
local notation "η" => genericPoint X

include hd hi in
theorem exists_finite_relative_representative (a : K X.functionField d) :
    ∃ (T : Finset (closedPoints X)) (h : η ∈ punctured T) (b : K Γ(X, punctured T) d)
      (s : (𝓖).obj.obj (op (testObj (punctured T)))),
      forgetCongruence I _ d s = milnorOpenSection (punctured T) d b ∧
      RingMilnor.map (X.presheaf.germ (punctured T) (η) h).hom d b = a := by
  obtain ⟨A, hA, t, ht⟩ := exists_genericSection ((milnorGenericRelativeEquiv I hi d).symm a)
  obtain ⟨B, hB, i, c, hc⟩ := exists_milnorOpenSection hA (forgetCongruence I _ d t)
  obtain ⟨T, hT⟩ := (genericOne hd).exists_punctured_subset hB
  have j : punctured T ≤ B := by
    intro z hz
    rcases hT hz with h | h
    · exact h
    exact ((mem_awayPoint _ _).mp h (genericPoint_specializes z)).elim
  have h := (genericOne hd).mem_punctured T
  let b := RingMilnor.map (X.presheaf.map (homOfLE j).op).hom d c
  let s := (𝓖).obj.map (testMap j).op ((𝓖).obj.map (testMap i).op t)
  have hs : forgetCongruence I _ d s = milnorOpenSection (punctured T) d b := by
    unfold s
    rw [forgetCongruence_res, forgetCongruence_res, ← hc, milnorOpenSection_res]
  refine ⟨T, h, b, s, hs, ?_⟩
  have e : genericSection (𝓖) (punctured T) h s = (milnorGenericRelativeEquiv I hi d).symm a :=
    (genericSection_res h j _).trans ((genericSection_res hB i t).trans ht)
  exact (milnorGenericRelativeEquiv_section hi h s b hs).symm.trans
    ((congrArg (milnorGenericRelativeEquiv I hi d) e).trans
      ((milnorGenericRelativeEquiv I hi d).apply_symm_apply a))

/-- The closed summand of the actual relative coniveau boundary. -/
def relativeLocalDifferential (d : ℕ) :
    K X.functionField d →+ ClosedPointH (relative (symbolsFunctor d) I) x 1 :=
  let F := relative (symbolsFunctor d) I
  (projection F x 1).comp ((pointBoundary F (genericOne hd) 0).comp
    (milnorGenericRelativeEquiv I hi d).symm.toAddMonoidHom)

theorem onFinite_relativeLocalDifferential {y : U.left} (c : Centre U x y)
    (he : ∀ z ∈ S, x ≠ z → ∀ t : U.left, U.hom t ≠ z.val)
    (h : η ∈ punctured S) (a : K Γ(X, punctured S) d)
    (s : (𝓖).obj.obj (op (testObj (punctured S))))
    (hs : forgetCongruence I _ d s = milnorOpenSection (punctured S) d a) :
    onFinite (𝓖) U c.outside 1 (relativeLocalDifferential hd I hi x d
        (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom d a)) =
      supportSectionBoundary (𝓖) (openInclusion U (awayPoint y))
        ((𝓖).obj.map (toOpen U (c.outside_support he)).op s) := by
  let b : FiniteSupportH (𝓖) S 1 := relSectionBoundary (𝓖) (le_top : punctured S ≤ ⊤) s
  have e := (milnorGenericRelativeEquiv I hi d).symm_apply_eq.mpr
    (milnorGenericRelativeEquiv_section hi h s a hs).symm
  have ht := (congrArg (pointBoundary (𝓖) (genericOne hd) 0) e).trans
    (pointBoundary_genericSection hd h s)
  exact (congrArg (onFinite (𝓖) U c.outside 1) (congrArg (projection (𝓖) x 1) ht)).trans
    ((onFinite_projection (c.outside_support he) c.outside he b).trans
      (onFinite_boundary (c.outside_support he) s))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
