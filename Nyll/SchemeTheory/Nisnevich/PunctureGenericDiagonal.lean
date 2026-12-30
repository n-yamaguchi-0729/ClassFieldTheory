/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureCurveRestriction

/-! # The generic-to-curve coniveau map on normal surfaces

The codimension-one boundaries of any generic class have finite
support. Restriction to any puncture recovers the simultaneous
boundary there. This proves that two consecutive coniveau
differentials compose to zero directly on the local groups. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open MilnorSupport

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] {z : closedPoints X}
    (hd : ∀ w : closedPoints X, coheight w.val = 2)

local notation "η" => genericPoint X

include hd in
theorem curve_dvr (p : PointOne X) : IsDiscreteValuationRing (X.presheaf.stalk p.val) :=
  isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_of_curve hd p)

/-- The first coniveau differential on a normal surface. -/
def genericDiagonal (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    PointH F (η) 0 →+ ⨁ p : PointOne X, PointH F p.val 1 where
  toFun a := by
    classical
    refine DFinsupp.mk' (fun p : PointOne X => ?_) ?_
    · let := curve_dvr hd p
      exact codimOneBoundary F p.val a
    refine Trunc.mk (Classical.choice ?_)
    obtain ⟨U, h, s, hs⟩ := exists_genericSection a
    let T := finite_curves_outside hd h
    refine ⟨⟨T.toFinset.val, fun p => or_iff_not_imp_left.mpr ?_⟩⟩
    intro hp
    have hu : p.val ∈ U := by
      by_contra e
      exact hp (T.mem_toFinset.mpr e)
    let := curve_dvr hd p
    exact (codimOneBoundary_eq_zero_iff p.val a).mpr ⟨U, hu, h, s, hs⟩
  map_zero' := DFinsupp.ext fun p =>
    letI := curve_dvr hd p
    map_zero (codimOneBoundary F p.val)
  map_add' a b := DFinsupp.ext fun p =>
    letI := curve_dvr hd p
    map_add (codimOneBoundary F p.val) a b

theorem genericDiagonal_apply (p : PointOne X) (a : PointH F (η) 0) :
    letI := curve_dvr hd p
    genericDiagonal hd F a p = codimOneBoundary F p.val a := rfl

theorem localizeCurves_genericDiagonal (a : PointH F (η) 0) :
    localizeCurves hd F z 1 (genericDiagonal hd F a) = supportDiagonal (hd z) F a := by
  apply component_ext (hd z)
  intro q
  rw [component_localizeCurves, component_supportDiagonal]
  exact genericDiagonal_apply hd (curveOfBranch hd q) a

theorem coniveauDifferential_genericDiagonal (a : PointH F (η) 0) :
    coniveauDifferential F 1 (genericDiagonal hd F a) = 0 := by
  apply DFinsupp.ext
  intro w
  rw [coniveauDifferential_local hd, localizeCurves_genericDiagonal, forgetPairs_supportDiagonal,
    map_zero, DFinsupp.zero_apply]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
