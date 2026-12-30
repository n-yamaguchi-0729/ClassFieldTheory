/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenEtaleChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleSection

/-! # The weighted flag symbol as a section of the Nisnevich Milnor sheaf -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ}

local notation "F" => absolute (symbolsFunctor (n + 2)) X

theorem generic_weightedSection {x : X} {a : ParameterFlag (X.presheaf.stalk x)}
    (c : FlagChart x a) (z : K Γ(X, c.U) n) :
    milnorGenericEquiv X (n + 2) (genericSection (F) c.overlap c.generic_mem_overlap
      (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol z))) =
        Weighted.flagSymbol x a (RingMilnor.map (X.presheaf.germ c.U x c.h).hom n z) := by
  rw [milnorGenericEquiv_section]
  exact c.weightedSymbol_eq z

variable (P : X.Etale) [IsIntegral P.left] [IsLocallyNoetherian P.left]
    {y : P.left} {a : ParameterFlag (X.presheaf.stalk (schemeMap P y))}
    (c : FlagChart (schemeMap P y) a) (e : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : ringKrullDim (X.presheaf.stalk (schemeMap P y)) = 2)

theorem pull_weightedTestSection (z : K Γ(X, c.U) n) :
    (F).obj.map (toOpen P (c.preimage_overlap e hd).ge).op
      (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol z)) =
        milnorTestSection P (c.pull e hd).overlap (n + 2)
          ((c.pull e hd).weightedSymbol (RingMilnor.map ((schemeMap P).app c.U).hom n z)) := by
  rw [openSection_toOpen, c.pull_weightedSymbol e hd]

theorem pull_weightedSection (z : K Γ(X, c.U) n) :
    (restrictAbsoluteIso P (symbolsFunctor (n + 2))).hom.hom.app
      (op (testObj (c.pull e hd).overlap))
      ((F).obj.map (toOpen P (c.preimage_overlap e hd).ge).op
        (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol z))) =
          milnorOpenSection (c.pull e hd).overlap (n + 2)
            ((c.pull e hd).weightedSymbol (RingMilnor.map ((schemeMap P).app c.U).hom n z)) := by
  rw [c.pull_weightedTestSection P e hd z, restrictAbsoluteIso_milnorTestSection]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart
