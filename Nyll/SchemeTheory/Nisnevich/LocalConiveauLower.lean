/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGeometric
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauResidue
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauTerms

/-! # Lower-dimensional symbols for a local coniveau complex

The two degrees below a point of codimension `r + 2` are all that enter
the presentation of its punctured cohomology. We first need compatibility
only on arrows where the point closure has a regular local ring.
-/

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

/-- Symbols in the two preceding degrees, with compatibility on regular arrows. -/
structure LowerSymbols (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X)
    (r n : ℕ) where
  /-- Symbols on curves through the point in the local scheme. -/
  curve (y : Stratum x (r + 1)) :
    K (X.residueField y.val) (n + 1) →+ PointH F y.val (r + 1)
  /-- Symbols on surfaces through the point in the local scheme. -/
  surface (z : Stratum x r) :
    K (X.residueField z.val) (n + 2) →+ PointH F z.val r
  /-- On a regular arrow, the symbol takes tame residue to the boundary. -/
  compatible (z : Stratum x r) (y : Stratum x (r + 1)) (h : z.val ⤳ y.val)
    (hv : IsDiscreteValuationRing
      (closureStalk (immediate_of_coheight z.property.2 y.property.2 h)))
    (a : K (X.residueField z.val) (n + 2)) :
    residue y.property.2 ⟨z.val, h, z.property.2⟩ F r (surface z a) =
      curve y (milnorResidue (immediate_of_coheight z.property.2 y.property.2 h) (n + 1) a)

namespace LowerSymbols

variable (b : LowerSymbols F x r n) (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

open Classical in
/-- A single local curve contributes to the last direct sum. -/
def curveTerm (y : Stratum x (r + 1)) :
    K (X.residueField y.val) (n + 1) →+ Terms F x (r + 1) (r + 1) :=
  (DirectSum.of (fun z : Stratum x (r + 1) => PointH F z.val (r + 1)) y).comp (b.curve y)

/-- Class of a single local curve in the punctured cohomology. -/
def curveAt (y : Stratum x (r + 1)) :
    K (X.residueField y.val) (n + 1) →+ Germ F x (r + 1) :=
  (termsToGerm hd F (r + 1)).comp (b.curveTerm y)

theorem germBoundary_curveAt (y : Stratum x (r + 1))
    (a : K (X.residueField y.val) (n + 1)) :
    Puncture.germBoundary F x (r + 1) (b.curveAt hd y a) =
      residue hd y F (r + 1) (b.curve y a) := by
  classical
  rw [curveAt, curveTerm, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, termsToGerm_of]
  rfl

end LowerSymbols

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
