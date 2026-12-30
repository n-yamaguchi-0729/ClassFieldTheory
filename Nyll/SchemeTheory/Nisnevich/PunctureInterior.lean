/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranchUnit
public import Nyll.SchemeTheory.Nisnevich.PunctureDiagonal
public import Nyll.SchemeTheory.Nisnevich.PunctureModulus
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericRelative

/-! # Projecting the relative pair group to interior branches

On an interior branch the local term of the Milnor sheaf with
modulus is the same residue group as for the absolute sheaf. The
projection to all interior units detects classes whose boundary
components vanish. -/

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
open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    (I : X.IdealSheafData)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "N" => relative (symbolsFunctor 2) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "η" => genericPoint X
local notation "R" => X.presheaf.stalk x
local notation "J" => I.stalkIdeal x

omit [IsIntegral X] [IsNoetherian X] [IsNormal X] in
theorem Branch.mem_support_iff (q : Branch x) :
    q.val ∈ I.support ↔ (J) ≤ q.prime.val.asIdeal := by
  have e : pointOfHeightOnePrime q.prime = q.val := congrArg Subtype.val q.point_prime
  exact e ▸ Puncture.mem_support_iff I x q.prime

/-- Interior unit coordinates of a germ with supports. -/
def interiorValue : PairGerm (N) x 1 →+ BranchTerms (J) :=
  (restrictResidues (J)).comp ((residueEquiv hd).toAddMonoidHom.comp (pairChange (ι) x 1))

theorem interiorValue_prime (q : Branch x) (h : q.val ∉ I.support) (a : PairGerm (N) x 1) :
    interiorValue hd I a ⟨q.prime, (q.mem_support_iff I).not.mp h⟩ =
      q.unitEquiv (milnorPointInclusionEquiv I q.val h 2 1 (component q hd (N) 1 a)) :=
  (residueEquiv_prime hd q (pairChange (ι) x 1 a)).trans
    (congrArg q.unitEquiv (component_pairChange (ι) hd q a))

/-- The local morphism used on an interior prime. -/
def interiorCoordinate (p : InteriorPrime (J)) :
    PointH (N) (pointOfHeightOnePrime p.val) 1 ≃+ Additive (Kappa p.val)ˣ :=
  letI : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime p.val)) :=
    Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x p.val)
  (milnorPointInclusionEquiv I (pointOfHeightOnePrime p.val)
    ((mem_support_iff I x p.val).not.mpr p.property) 2 1).trans
      ((codimOneResidueEquiv (pointOfHeightOnePrime p.val) 1).trans (stalkBranchEquiv x p.val))

theorem interiorValue_apply (p : InteriorPrime (J)) (a : PairGerm (N) x 1) :
    interiorValue hd I a p =
      interiorCoordinate I p
        (component (heightOnePrimeEquivCoheightOneGenerization x p.val) hd (N) 1 a) := by
  change stalkDivisorEquiv x (divisorEquiv hd (pairChange (ι) x 1 a)) p.val = _
  rw [stalkDivisorEquiv_apply, divisorEquiv_apply, component_pairChange]
  rfl

/-- The supported germ has no component along a divisor in the boundary. -/
def NoBoundary (a : PairGerm (N) x 1) : Prop :=
  ∀ q : Branch x, q.val ∈ I.support → component q hd (N) 1 a = 0

theorem eq_of_interiorValue {a b : PairGerm (N) x 1}
    (ha : NoBoundary hd I a) (hb : NoBoundary hd I b)
    (e : interiorValue hd I a = interiorValue hd I b) : a = b := by
  apply component_ext hd
  intro q
  by_cases h : q.val ∈ I.support
  · rw [ha q h, hb q h]
  apply (milnorPointInclusionEquiv I q.val h 2 1).injective
  apply q.unitEquiv.injective
  rw [← interiorValue_prime hd I q h, ← interiorValue_prime hd I q h, e]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
