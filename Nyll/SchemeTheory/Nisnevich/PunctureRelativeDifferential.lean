/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureRelativePoint
public import Nyll.SchemeTheory.Nisnevich.PunctureDifferential
public import Nyll.SchemeTheory.Nisnevich.Coniveau

/-! # The coniveau differential on an interior branch

At an incident flag the coniveau differential sends a class at
the generic point of the curve to the local boundary of the
corresponding branch unit. A branch principal unit therefore maps
to zero. At nonincident flags the entry vanishes for every sheaf. -/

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

theorem interiorAt_unitOfPrime (q : Branch x) (h : q.val ∉ I.support)
    (p : InteriorPrime (J)) (e : heightOnePrimeEquivCoheightOneGenerization x p.val = q)
    (a : PointH (N) q.val 1) :
    letI := q.dvr
    interiorAt hd I p (q.unitOfPrime p.val e (codimOneInteriorEquiv I q.val h 1 a)) =
      includeBranch hd q (N) 1 a := by
  subst q
  exact congrArg (includeBranch hd _ (N) 1) ((interiorCoordinate I p).symm_apply_apply a)

theorem interiorPoint_putBranch (q : Branch x) (h : q.val ∉ I.support)
    (a : PointH (N) q.val 1) :
    letI := q.dvr
    interiorPoint hd I (putBranch (J) ⟨q.prime, (q.mem_support_iff I).not.mp h⟩
      (q.unitOfPrime q.prime q.point_prime (codimOneInteriorEquiv I q.val h 1 a))) =
        germBoundary (N) x 1 (forgetPairs (N) x 1 (includeBranch hd q (N) 1 a)) := by
  let := q.dvr
  rw [interiorPoint, AddMonoidHom.comp_apply, interiorGerm, AddMonoidHom.comp_apply,
    interiorLift_putBranch]
  exact congrArg (germBoundary (N) x 1) (congrArg (forgetPairs (N) x 1)
    (interiorAt_unitOfPrime hd I q h ⟨q.prime, (q.mem_support_iff I).not.mp h⟩ q.point_prime a))

variable {z : closedPoints X} (hz : coheight z.val = 2)
    (p : PointOne X) (hp : p.val ⤳ z.val) (h : p.val ∉ I.support)

local notation "q" => incident hz p hp
local notation "B" => I.stalkIdeal z.val

omit [IsIntegral X] [IsNormal X] in
open Classical in
theorem coniveauDifferential_nonincident (he : ¬ p.val ⤳ z.val) (a : PointH F p.val n) :
    coniveauDifferential F n
      (DirectSum.of (fun r : PointOne X => PointH F r.val n) p a) z = 0 := by
  rw [coniveauDifferential_of]
  change closedPointLocalEquiv F z (n + 1) (projection F z (n + 1) (pointBoundary F p n a)) = 0
  rw [pointBoundary_off_closure z p he, map_zero]

open Classical in
theorem coniveauDifferential_interiorPoint (a : PointH (N) p.val 1) :
    letI : IsDiscreteValuationRing (X.presheaf.stalk p.val) := (q).dvr
    coniveauDifferential (N) 1
      (DirectSum.of (fun r : PointOne X => PointH (N) r.val 1) p a) z =
        interiorPoint hz I (putBranch (B) ⟨(q).prime, ((q).mem_support_iff I).not.mp h⟩
          ((q).unitOfPrime (q).prime (q).point_prime (codimOneInteriorEquiv I p.val h 1 a))) := by
  let : IsDiscreteValuationRing (X.presheaf.stalk p.val) := (q).dvr
  rw [coniveauDifferential_of]
  exact (pointBoundary_local hz p hp a).trans (interiorPoint_putBranch hz I (q) h a).symm

variable (hi : genericPoint X ∉ I.support) [IsRegularLocalRing (X.presheaf.stalk z.val)]

attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

include hi in
open Classical in
theorem coniveauDifferential_eq_zero_of_branchPrincipal (a : PointH (N) p.val 1)
    (ha : letI : IsDiscreteValuationRing (X.presheaf.stalk p.val) := (q).dvr
          (q).unitOfPrime (q).prime (q).point_prime (codimOneInteriorEquiv I p.val h 1 a) ∈
            branchPrincipal (B) (q).prime) :
    coniveauDifferential (N) 1
      (DirectSum.of (fun r : PointOne X => PointH (N) r.val 1) p a) z = 0 := by
  rw [coniveauDifferential_interiorPoint I hz p hp h a]
  exact AddMonoidHom.mem_ker.mp (interiorPoint_relations hz I hi
    (putBranch_mem_relations (B) ⟨(q).prime, ((q).mem_support_iff I).not.mp h⟩ ha))

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
