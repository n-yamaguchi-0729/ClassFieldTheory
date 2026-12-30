/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureCurveMoving
public import Nyll.SchemeTheory.Nisnevich.PuncturePointDescent
public import Nyll.SchemeTheory.Nisnevich.ConiveauCoefficients

/-! # Evaluation of a relative coniveau relation at a closed point -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open scoped DirectSum
open RingMilnor RingMilnor.Surface

attribute [local instance] smallNisnevichGrothendieck IsNormal.stalk_normal

variable {X : Scheme.{u}} [IsIntegral X]
    (hd : ∀ w : closedPoints X, coheight w.val = 2) (z : closedPoints X)

theorem localizeCurves_natural [NoetherianSpace X]
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) {n : ℕ}
    (a : ⨁ p : PointOne X, PointH F p.val n) :
    pairChange t z.val n (localizeCurves hd F z n a) =
      localizeCurves hd G z n (curveSumMap t n a) := by
  apply component_ext (hd z)
  intro q
  rw [component_pairChange, component_localizeCurves, component_localizeCurves]
  rfl

variable [IsNoetherian X] [IsNormal X] (I : X.IdealSheafData)

local notation "N" => relative (symbolsFunctor 2) I
local notation "M" => absolute (symbolsFunctor 2) X
local notation "J" => I.stalkIdeal z.val
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "C" => ⨁ c : PointOne X, PointH (N) c.val 1

omit [IsNormal X] in
theorem noBoundary_localizeCurves (a : C) (ha : ∀ c, c.val ∈ I.support → a c = 0) :
    NoBoundary (hd z) I (localizeCurves hd (N) z 1 a) := by
  intro q hq
  rw [component_localizeCurves]
  exact ha _ hq

/-- For a family with all boundary terms zero the relative differential
factors through the branch sum, including at singular closed points. -/
theorem interiorPoint_localizeCurves (a : C) (ha : ∀ c, c.val ∈ I.support → a c = 0) :
    interiorPoint (hd z) I (interiorValue (hd z) I (localizeCurves hd (N) z 1 a)) =
      coniveauDifferential (N) 1 a z := by
  rw [interiorPoint, AddMonoidHom.comp_apply, interiorGerm, AddMonoidHom.comp_apply,
    interiorLift_interiorValue _ _ _ (noBoundary_localizeCurves hd z I a ha),
    coniveauDifferential_local hd]

variable (hi : genericPoint X ∉ I.support) {A : Type v} [AddCommGroup A]
    (φ : BranchTerms (I.stalkIdeal z.val) →+ A)

include hi in
/-- A branch evaluation extending to pointed étale charts kills the local
restriction of any coniveau relation at which the differential vanishes. -/
theorem evaluation_eq_zero (h : HasChartExtensions (hd z) I φ)
    (a : C) (ha : ∀ c, c.val ∈ I.support → a c = 0)
    (hz : coniveauDifferential (N) 1 a z = 0) :
    φ (restrictResidues (J) (residueEquiv (hd z)
      (localizeCurves hd (M) z 1 (curveSumMap ι 1 a)))) = 0 := by
  rw [← localizeCurves_natural]
  apply AddMonoidHom.mem_ker.mp
  apply h.ker_le (hd z) I hi φ
  change interiorPoint (hd z) I (interiorValue (hd z) I (localizeCurves hd (N) z 1 a)) = 0
  rw [interiorPoint_localizeCurves hd z I a ha, hz]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
