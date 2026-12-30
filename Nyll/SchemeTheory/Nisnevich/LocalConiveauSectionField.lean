/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionStalk

import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.OutsideFamily

/-! # Fraction and residue field coordinates on a local section -/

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

namespace Section

variable (x : X) (j : PrimeSpectrum (X.presheaf.stalk x))
    (p : PrimeSpectrum (X.presheaf.stalk x ⧸ j.asIdeal))

local notation "R" => X.presheaf.stalk x
local notation "S" => (R) ⧸ j.asIdeal
local notation "w" => X.fromSpecStalk x j
local notation "v" => X.fromSpecStalk x (overPrime j.asIdeal p)
local notation "θ" => quotStalkEquivClosureStalk x j
local notation "Z" => IdealSheafData.subscheme (integralComponentAt (w))
local notation "ι" => IdealSheafData.subschemeι (integralComponentAt (w))
local notation "t" => fromSpecStalkClosurePoint x j
local notation "u₀" => pointClosurePoint (w) (Specializes.mem_closure (specializes_over x j p))
local notation "A" => Localization.AtPrime p.asIdeal

/-- The residue field at the prime of a section is the residue field of
the corresponding point in the ambient scheme. -/
def curveEquiv : IsLocalRing.ResidueField (A) ≃+* X.residueField (v) :=
  (IsLocalRing.ResidueField.mapEquiv (localEquiv x j p)).trans
    (pointClosureResidueFieldEquiv (w) (specializes_over x j p).mem_closure)

theorem curveEquiv_mk (a : R) :
    curveEquiv x j p
        (IsLocalRing.residue (A) (algebraMap (S) (A) (Ideal.Quotient.mk j.asIdeal a))) =
      X.residue (v) (X.presheaf.stalkSpecializes (specializes_fromSpecStalk x _) a) := by
  have e := (localEquiv_algebraMap x j p (Ideal.Quotient.mk j.asIdeal a)).trans
    ((ι).stalkSpecializes_stalkMap_apply (u₀) (t) (specializes_closure x j p) a).symm
  exact (congrArg (fun b => pointClosureResidueFieldEquiv (w)
      (specializes_over x j p).mem_closure ((Z).residue (u₀) b)) e).trans
    (pointClosureResidueFieldEquiv_residue (w) (u₀) (specializes_over x j p).mem_closure _)

theorem field_square :
    letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (u₀)
    (algebraMap ((Z).presheaf.stalk (u₀)) (X.residueField (w))).comp
        (localEquiv x j p).toRingHom =
      (primeFieldEquiv x j (FractionRing (S))).toRingHom.comp
        (algebraMap (A) (FractionRing (S))) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (u₀)
  apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
  apply RingHom.ext
  intro a
  change algebraMap ((Z).presheaf.stalk (u₀)) (X.residueField (w))
      (localEquiv x j p (algebraMap (S) (A) a)) =
    primeFieldEquiv x j (FractionRing (S))
      (algebraMap (A) (FractionRing (S)) (algebraMap (S) (A) a))
  rw [localEquiv_algebraMap, ← IsScalarTower.algebraMap_apply]
  exact (congrArg (pointClosureFunctionFieldEquiv (w))
    (algebraMap_stalk_functionField_algebraMap (specializes_closure x j p) ((θ) a))).trans
      (primeFieldEquiv_algebraMap x j (FractionRing (S)) a).symm

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
