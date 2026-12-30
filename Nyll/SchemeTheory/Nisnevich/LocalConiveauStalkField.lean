/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauStalkDimension
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureQuotientStalk
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureSummandIdentity

/-! # Field coordinates for a point of a local scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow IsRegularLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {s : ℕ}

open RingMilnor

variable (x : X) (p : PrimeSpectrum (X.presheaf.stalk x))

local notation "R" => X.presheaf.stalk x
local notation "A" => (R) ⧸ p.asIdeal
local notation "w" => X.fromSpecStalk x p
local notation "θ" => quotStalkEquivClosureStalk x p
local notation "t" => fromSpecStalkClosurePoint x p

variable (L : Type u) [Field L] [Algebra (X.presheaf.stalk x ⧸ p.asIdeal) L]
    [IsFractionRing (X.presheaf.stalk x ⧸ p.asIdeal) L]

/-- The fraction field of the prime quotient as the residue field of the generization. -/
def primeFieldEquiv : L ≃+* X.residueField (w) :=
  letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (t)
  letI := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (t)
  IsFractionRing.ringEquivOfRingEquiv (θ)

theorem primeFieldEquiv_algebraMap (a : A) :
    letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (t)
    primeFieldEquiv x p L (algebraMap (A) L a) =
      algebraMap ((integralComponentAt (w)).subscheme.presheaf.stalk (t))
        (X.residueField (w)) ((θ) a) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (t)
  let := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (t)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (θ) a

theorem primeFieldEquiv_mk (a : R) :
    primeFieldEquiv x p L (algebraMap (A) L (Ideal.Quotient.mk p.asIdeal a)) =
      X.residue (w) (X.presheaf.stalkSpecializes (specializes_fromSpecStalk x p) a) :=
  (primeFieldEquiv_algebraMap x p L (Ideal.Quotient.mk p.asIdeal a)).trans
    (pointClosureFunctionFieldEquiv_algebraMap_stalkMap (w) (t)
      (specializes_fromSpecStalk x p) a)

/-- The closed residue field of the prime quotient as the residue field at the base point. -/
def primeClosedEquiv [IsLocalRing (X.presheaf.stalk x ⧸ p.asIdeal)] :
    IsLocalRing.ResidueField (A) ≃+* X.residueField x :=
  (IsLocalRing.ResidueField.mapEquiv (θ)).trans
    (pointClosureResidueFieldEquiv (w) (mem_closure_fromSpecStalk x p))

theorem primeClosedEquiv_mk [IsLocalRing (X.presheaf.stalk x ⧸ p.asIdeal)]
    (a : R) : primeClosedEquiv x p
      (IsLocalRing.residue (A) (Ideal.Quotient.mk p.asIdeal a)) = X.residue x a :=
  pointClosureResidueFieldEquiv_residue (w) (t) (mem_closure_fromSpecStalk x p) a

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
