/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGeneric
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenStalk

/-! # The first two terms of local coniveau with Milnor coefficients -/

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

open RingMilnor MilnorSupport RingMilnor.Surface

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]

local notation "R" => X.presheaf.stalk x
local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X

theorem residue_milnor (hd : coheight x = ((0 + 1 : ℕ) : ℕ∞))
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (a : K X.functionField (n + 1)) :
    codimOneResidueEquiv x n
      (residue hd (generic x) (absolute (symbolsFunctor (n + 1)) X) 0
        ((milnorGenericEquiv X (n + 1)).symm a)) = stalkResidue x n a := by
  rw [residue_generic]
  exact codimOneResidueEquiv_milnor x a

/-- Generic term in function field coordinates. -/
def fieldEquiv (x : X) (n : ℕ) :
    Terms (absolute (symbolsFunctor n) X) x 0 0 ≃+ K X.functionField n :=
  (genericEquiv _ x 0).symm.trans (milnorGenericEquiv X n)

/-- First positive term in residue field coordinates. -/
def divisorEquiv (x : X) (n : ℕ) :
    Terms (M n) x 1 1 ≃+ Puncture.Weighted.StalkDivisors x n :=
  DirectSum.congrAddEquiv fun p => by
    letI := Puncture.Branch.dvr p
    exact codimOneResidueEquiv p.val (n + 1)

theorem divisorEquiv_apply (a : Terms (M n) x 1 1) (p : Puncture.Branch x) :
    letI := p.dvr
    divisorEquiv x n a p = codimOneResidueEquiv p.val (n + 1) (a p) := rfl

theorem divisorEquiv_termBoundary (a : Terms (M n) x 0 0) (p : Puncture.Branch x) :
    letI := p.dvr
    divisorEquiv x n (termBoundary (M n) x 0 0 a) p =
      stalkResidue p.val (n + 1) (fieldEquiv x (n + 2) a) := by
  let := p.dvr
  obtain ⟨b, rfl⟩ := (genericEquiv (M n) x 0).surjective a
  rw [divisorEquiv_apply]
  refine (congrArg (codimOneResidueEquiv p.val (n + 1))
    (termBoundary_generic (F := M n) (x := x) p b)).trans ?_
  have he : fieldEquiv x (n + 2) (genericEquiv (M n) x 0 b) =
      milnorGenericEquiv X (n + 2) b :=
    congrArg (milnorGenericEquiv X (n + 2)) ((genericEquiv (M n) x 0).symm_apply_apply b)
  rw [he]
  refine Eq.trans ?_ (codimOneResidueEquiv_milnor p.val (n := n + 1)
    (milnorGenericEquiv X (n + 2) b))
  exact congrArg (fun z => codimOneResidueEquiv p.val (n + 1) (codimOneBoundary (M n) p.val z))
    ((milnorGenericEquiv X (n + 2)).symm_apply_apply _).symm

/-- First positive term indexed by the height-one primes of the stalk. -/
def primeEquiv (x : X) (n : ℕ) :
    Terms (M n) x 1 1 ≃+ Gersten.Residues (X.presheaf.stalk x) n :=
  (divisorEquiv x n).trans (Puncture.Weighted.stalkDivisorEquiv x n)

theorem primeEquiv_termBoundary (a : Terms (M n) x 0 0) :
    primeEquiv x n (termBoundary (M n) x 0 0 a) = Gersten.residues (R) n
      (Puncture.Weighted.stalkFunctionEquiv x n (fieldEquiv x (n + 2) a)) :=
  Puncture.Weighted.stalkDivisorEquiv_residues x n _ _ (divisorEquiv_termBoundary a)

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
