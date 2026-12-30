/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldMap

/-! # The flag symbol as a section of the Nisnevich Milnor sheaf -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

local notation "F" => absolute (symbolsFunctor 2) X

theorem generic_milnorOpenSection {x : X} {a : ParameterFlag (X.presheaf.stalk x)}
    (c : FlagChart x a) :
    milnorGenericEquiv X 2 (genericSection (F) c.overlap c.generic_mem_overlap
      (milnorOpenSection c.overlap 2 (symbol c.b))) = flagSymbol x a := by
  rw [milnorGenericEquiv_section]
  exact c.symbol_eq

variable (P : X.Etale) [IsIntegral P.left] [IsLocallyNoetherian P.left]
    {y : P.left} {a : ParameterFlag (X.presheaf.stalk (schemeMap P y))}
    (c : FlagChart (schemeMap P y) a) (e : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : ringKrullDim (X.presheaf.stalk (schemeMap P y)) = 2)

theorem pull_milnorTestSection :
    (F).obj.map (toOpen P (c.preimage_overlap e hd).ge).op
      (milnorOpenSection c.overlap 2 (symbol c.b)) =
        milnorTestSection P (c.pull e hd).overlap 2 (symbol (c.pull e hd).b) := by
  rw [openSection_toOpen, c.pull_symbol e hd]

theorem pull_milnorOpenSection :
    (restrictAbsoluteIso P (symbolsFunctor 2)).hom.hom.app (op (testObj (c.pull e hd).overlap))
      ((F).obj.map (toOpen P (c.preimage_overlap e hd).ge).op
        (milnorOpenSection c.overlap 2 (symbol c.b))) =
          milnorOpenSection (c.pull e hd).overlap 2 (symbol (c.pull e hd).b) := by
  rw [c.pull_milnorTestSection P e hd, restrictAbsoluteIso_milnorTestSection]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.FlagChart
