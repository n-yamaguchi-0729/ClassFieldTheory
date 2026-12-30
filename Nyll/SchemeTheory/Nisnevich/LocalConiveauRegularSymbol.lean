/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularPair

/-! # Residue-field symbols at regular points of arbitrary positive codimension -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

open Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable [IsNoetherian X]

open Puncture MilnorSupport

variable {d : ℕ}

variable [IsIntegral X] [IsNormal X]

local notation "M" d:max => absolute (symbolsFunctor d) X

/-- The residue symbol at a regular point. The equality keeps the sheaf
coefficient fixed in successive codimensions. -/
def regularSymbolOfEq (d : ℕ) (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] :
    ∀ (r n : ℕ), coheight x = ((r + 1 : ℕ) : ℕ∞) → d = n + (r + 1) →
      (K (X.residueField x) n →+ PointH (M d) x (r + 1))
  | 0, n, hd, h => by
    subst d
    have := isDiscreteValuationRing_stalk_of_coheight_eq_one (x := x) hd
    exact (codimOneResidueEquiv x n).symm.toAddMonoidHom
  | r + 1, n, hd, h => (RegularPair.family X d r n h).high x hd inferInstance

variable [IsRegularLocalRing (X.presheaf.stalk x)]

/-- The canonical map from Milnor symbols over the residue field,
in positive codimension and nonnegative remaining weight. -/
def regularSymbol (hd : coheight x = ((r + 1 : ℕ) : ℕ∞)) (n : ℕ) :
    K (X.residueField x) n →+ PointH (M (n + (r + 1))) x (r + 1) :=
  regularSymbolOfEq (n + (r + 1)) x r n hd rfl

theorem regularSymbol_one (hd : coheight x = 1) (n : ℕ) :
    letI := isDiscreteValuationRing_stalk_of_coheight_eq_one (x := x) hd
    regularSymbol (r := 0) hd n = (codimOneResidueEquiv x n).symm.toAddMonoidHom := rfl

theorem regularSymbol_two (hd : coheight x = 2) (n : ℕ) :
    regularSymbol (r := 1) hd n = Weighted.symbolPoint hd n := rfl

theorem regularPair_low (hd : coheight x = ((r + 1 : ℕ) : ℕ∞))
    (h : d = n + (r + 2)) (h' : d = n + 1 + (r + 1)) :
    (RegularPair.family X d r n h).low x hd inferInstance =
      regularSymbolOfEq d x r (n + 1) hd h' := by
  cases r with
  | zero =>
    subst d
    rfl
  | succ r => rfl

/-- For every immediate specialization with regular closure, the two successive
symbols identify geometric Milnor residue and the local coniveau boundary. -/
theorem residue_regularSymbolOfEq (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))
    (y : Stratum x (r + 1)) (h : d = n + (r + 2)) (h' : d = n + 1 + (r + 1))
    (hv : IsDiscreteValuationRing (closureStalk
      (immediate_of_coheight y.property.2 hd y.property.1)))
    (a : K (X.residueField y.val) (n + 1)) :
    letI := stalk_regular_of_specializes y.property.1
    residue hd y (M d) (r + 1) (regularSymbolOfEq d y.val r (n + 1) y.property.2 h' a) =
      regularSymbolOfEq d x (r + 1) n hd h
        (milnorResidue (immediate_of_coheight y.property.2 hd y.property.1) n a) := by
  have := stalk_regular_of_specializes y.property.1
  rw [← regularPair_low y.property.2 h h']
  exact (RegularPair.family X d r n h).compatible x hd inferInstance y inferInstance hv a

/-- The lower symbols used in the recursive construction. -/
def regularLower (h : d = n + (r + 3)) (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    LowerSymbols (M d) x (r + 1) n :=
  (RegularPair.family X d r (n + 1) (by omega)).lower x

theorem regularSymbolOfEq_succ (hd : coheight x = ((r + 3 : ℕ) : ℕ∞))
    (h : d = n + (r + 3)) :
    regularSymbolOfEq d x (r + 2) n hd h = (regularLower h x).symbolPoint hd := rfl

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
