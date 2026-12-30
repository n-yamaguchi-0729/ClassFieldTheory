/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleSymbol

/-! # The rational flag symbol with a Milnor coefficient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Weighted

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (x : X)
    (a : ParameterFlag (X.presheaf.stalk x)) {n : ℕ}

local notation "R" => X.presheaf.stalk x

/-- The two regular parameters followed by the image of a local Milnor class. -/
def flagSymbol (z : K (R) n) : K X.functionField (n + 2) :=
  prepend (genericUnit x a.ht.ne_zero) (prepend (genericUnit x (flag_s_ne_zero x a))
    (RingMilnor.map (algebraMap (R) X.functionField) n z))

theorem stalkFunctionEquiv_flagSymbol (z : K (R) n) :
    stalkFunctionEquiv x n (flagSymbol x a z) = Gersten.flagPair a z := by
  let g := (functionFieldEquivFractionRing x).toRingEquiv.toRingHom
  have e : g.comp (algebraMap (R) X.functionField) = algebraMap (R) (FractionRing (R)) :=
    RingHom.ext fun r => (functionFieldEquivFractionRing x).commutes r
  rw [stalkFunctionEquiv, symbolsEquiv_apply, flagSymbol, map_prepend, map_prepend,
    genericUnit_fraction, genericUnit_fraction, ← AddMonoidHom.comp_apply (RingMilnor.map g n),
    ← RingMilnor.map_comp, e]
  rfl

attribute [local instance] IsNormal.stalk_normal

theorem stalkBranchEquiv_flagSymbol [IsNormal X] (z : K (R) n) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x a.branch)
    stalkBranchEquiv x a.branch n
      (stalkResidue (pointOfHeightOnePrime a.branch) (n + 1) (flagSymbol x a z)) =
        Gersten.flagTerm a z := by
  intro hv
  rw [stalkBranchEquiv_stalkResidue, stalkFunctionEquiv_flagSymbol, Gersten.residueAt_flagPair]

theorem stalkDivisorEquiv_flagSymbol [IsNormal X] [DecidableEq (Branch x)] (z : K (R) n) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x a.branch)
    stalkDivisorEquiv x n (DirectSum.of (fun p : Branch x => K (X.residueField p.val) (n + 1))
      (heightOnePrimeEquivCoheightOneGenerization x a.branch)
      (stalkResidue (pointOfHeightOnePrime a.branch) (n + 1) (flagSymbol x a z))) =
        Gersten.single a.branch n (Gersten.flagTerm a z) := by
  intro hv
  rw [stalkDivisorEquiv_of, stalkBranchEquiv_flagSymbol]

theorem class_flagSymbol [IsNormal X] [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [DecidableEq (Branch x)] (z : K (R) n) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x a.branch)
    QuotientAddGroup.mk (stalkDivisorEquiv x n
      (DirectSum.of (fun p : Branch x => K (X.residueField p.val) (n + 1))
        (heightOnePrimeEquivCoheightOneGenerization x a.branch)
        (stalkResidue (pointOfHeightOnePrime a.branch) (n + 1) (flagSymbol x a z)))) =
      Gersten.flagClass a n (RingMilnor.map (IsLocalRing.residue (R)) n z) := by
  intro hv
  rw [stalkDivisorEquiv_flagSymbol, Gersten.flagClass_of_map]

omit [IsLocallyNoetherian X] in
theorem generic_map_stalk_pullback {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X) [Etale f]
    (y : Y) (z : K (X.presheaf.stalk (f y)) n) :
    RingMilnor.map (f.denseFieldMap (denseRange_of_etale f)) n
      (RingMilnor.map (algebraMap (X.presheaf.stalk (f y)) X.functionField) n z) =
    RingMilnor.map (algebraMap (Y.presheaf.stalk y) Y.functionField) n
      (RingMilnor.map (f.stalkMap y).hom n z) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp,
    ← RingMilnor.map_comp]
  exact congrArg (fun g => RingMilnor.map g n z)
    (RingHom.ext fun r => f.functionFieldMap_algebraMap_stalk (denseRange_of_etale f) y r)

theorem flagSymbol_pullback {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [Etale f] (y : Y) (hd : ringKrullDim (X.presheaf.stalk (f y)) = 2)
    (b : ParameterFlag (X.presheaf.stalk (f y))) (z : K (X.presheaf.stalk (f y)) n) :
    RingMilnor.map (f.denseFieldMap (denseRange_of_etale f)) (n + 2) (flagSymbol (f y) b z) =
      flagSymbol y (pullFlag f y hd b) (RingMilnor.map (f.stalkMap y).hom n z) := by
  rw [flagSymbol, flagSymbol, map_prepend, map_prepend, generic_map_stalk_pullback]
  exact congrArg₂ (fun t s => prepend t (prepend s _))
    (Units.ext (f.functionFieldMap_algebraMap_stalk _ y b.t))
    (Units.ext (f.functionFieldMap_algebraMap_stalk _ y b.s))

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Weighted
