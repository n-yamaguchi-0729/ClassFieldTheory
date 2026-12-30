/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularSymbol

/-! # The codimension-three symbols and the weight-three presentation -/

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

omit [IsIntegral X] [IsNormal X] in
theorem LowerSymbols.ext {b c : LowerSymbols F x r n} (hc : ∀ y, b.curve y = c.curve y)
    (hs : ∀ z, b.surface z = c.surface z) : b = c := by
  cases b
  cases c
  congr
  · exact funext hc
  · exact funext hs

theorem RegularPair.family_zero (n : ℕ) :
    RegularPair.family X (n + 2) 0 n rfl = RegularPair.first X n := rfl

variable [IsRegularLocalRing (X.presheaf.stalk x)]

theorem RegularPair.first_lower (n : ℕ) :
    (RegularPair.first X (n + 1)).lower x = lowerThree x n := by
  apply LowerSymbols.ext
  · intro y
    rfl
  · intro z
    rfl

theorem regularLower_zero (n : ℕ) :
    regularLower (r := 0) (n := n) (d := n + 3) rfl x = lowerThree x n := by
  have he := congrArg
    (fun b : RegularPair (M (n + 3)) 0 (n + 1) => b.lower x)
    (RegularPair.family_zero (X := X) (n + 1))
  exact he.trans (RegularPair.first_lower n)

theorem regularSymbol_three (hd : coheight x = 3) (n : ℕ) :
    regularSymbol (r := 2) hd n = (lowerThree x n).symbolPoint hd := by
  exact (regularSymbolOfEq_succ (r := 0) (n := n) hd rfl).trans
    (congrArg (fun b : LowerSymbols (M (n + 3)) x 1 n => b.symbolPoint hd)
      (regularLower_zero n))

theorem regularLower_three_complete (hX : IsNagataScheme X) :
    (regularLower (r := 0) (n := 0) (d := 3) rfl x).Complete := by
  rw [regularLower_zero]
  exact lowerThree_complete hX

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
