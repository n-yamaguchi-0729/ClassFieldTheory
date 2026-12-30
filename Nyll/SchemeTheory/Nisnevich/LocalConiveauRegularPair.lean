/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularArrow

/-! # Induction of residue symbols in the codimension of a regular point -/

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

/-- Two consecutive families of point symbols compatible on regular arrows.
The two families live in one fixed sheaf, so iteration preserves the
coefficient even when passing to the next codimension. -/
structure RegularPair (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (r n : ℕ) where
  /-- The family at points of codimension `r + 1`. -/
  low (y : X) (hd : coheight y = ((r + 1 : ℕ) : ℕ∞))
      (hy : IsRegularLocalRing (X.presheaf.stalk y)) :
    K (X.residueField y) (n + 1) →+ PointH F y (r + 1)
  /-- The family at points of codimension `r + 2`. -/
  high (x : X) (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))
      (hx : IsRegularLocalRing (X.presheaf.stalk x)) :
    K (X.residueField x) n →+ PointH F x (r + 2)
  /-- Taking residue on a regular point closure computes the supported boundary. -/
  compatible (x : X) (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))
      (hx : IsRegularLocalRing (X.presheaf.stalk x))
      (y : Stratum x (r + 1)) (hy : IsRegularLocalRing (X.presheaf.stalk y.val))
      (hv : IsDiscreteValuationRing (closureStalk
        (immediate_of_coheight y.property.2 hd y.property.1)))
      (a : K (X.residueField y.val) (n + 1)) :
    residue hd y F (r + 1) (low y.val y.property.2 hy a) =
      high x hd hx (milnorResidue (immediate_of_coheight y.property.2 hd y.property.1) n a)

namespace RegularPair

/-- Restrict the two consecutive families to the local scheme. -/
def lower (b : RegularPair F r (n + 1)) (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] :
    LowerSymbols F x (r + 1) n where
  curve y := b.high y.val y.property.2 (stalk_regular_of_specializes y.property.1)
  surface z := b.low z.val z.property.2 (stalk_regular_of_specializes z.property.1)
  compatible z y h hv a :=
    b.compatible y.val y.property.2 (stalk_regular_of_specializes y.property.1)
      ⟨z.val, h, z.property.2⟩ (stalk_regular_of_specializes z.property.1) hv a

/-- The step of the induction, by the regular surface comparison. -/
def next (b : RegularPair F r (n + 1)) : RegularPair F (r + 1) n where
  low := b.high
  high x hd _ := (b.lower x).symbolPoint hd
  compatible x hd _ y _ hv a := (b.lower x).residue_symbol_of_regular hd y hv a

variable (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] [IsNormal X]

/-- The pair in codimensions one and two. -/
def first (n : ℕ) : RegularPair (absolute (symbolsFunctor (n + 2)) X) 0 n where
  low y hd _ :=
    letI := isDiscreteValuationRing_stalk_of_coheight_eq_one (x := y) hd
    (codimOneResidueEquiv y (n + 1)).symm.toAddMonoidHom
  high _ hd _ := Weighted.symbolPoint hd n
  compatible _ hd _ y _ hv a := Weighted.residue_symbolPoint hd y (.inl hv) a

/-- Two consecutive families, for arbitrary weight and codimension in range. -/
def family (d : ℕ) : ∀ (r n : ℕ), d = n + (r + 2) →
    RegularPair (absolute (symbolsFunctor d) X) r n
  | 0, n, h => h.symm ▸ first X n
  | r + 1, n, h => (family d r (n + 1) (by omega)).next

end RegularPair

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
