/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGeometric
public import Nyll.SchemeTheory.Nisnevich.PunctureIntegralComponent
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormClosed

/-! # Coordinates for an immediate specialization through a height-one prime -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow RingMilnor RingMilnor.Surface IsLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (hd : coheight x = 2) (p : HeightOnePrime (X.presheaf.stalk x))

local notation "R" => X.presheaf.stalk x
local notation "A" => (R) ⧸ p.val.asIdeal
local notation "z" => pointOfHeightOnePrime p
local notation "ε" => ResidueField.mapEquiv (localizationEquivStalkOfHeightOnePrime p)
local notation "θ" => quotEquivStalkClosurePointOfHeightOnePrime p

include hd in
theorem primeImmediate : IsImmediateSpecialization (pointOfHeightOnePrime p) x :=
  immediate_of_coheight (r := 1) (coheight_pointOfHeightOnePrime p) hd
    (pointOfHeightOnePrime_specializes p)

local notation "H" => primeImmediate hd p

theorem prime_coefficient_map (a : K (X.residueField (z)) (n + 1)) :
    RingMilnor.map (ε).toRingHom (n + 1) (Puncture.Weighted.stalkBranchEquiv x p n a) = a := by
  rw [← Puncture.stalkPrimeEquiv_symm x p]
  exact (Puncture.Weighted.stalkBranchEquiv x p n).symm_apply_apply a

theorem prime_residue_square [IsLocalRing (X.presheaf.stalk x ⧸ p.val.asIdeal)] :
    (pointClosureResidueFieldEquiv (z) (specializes_iff_mem_closure.mp (H).1)).toRingHom.comp
      (ResidueField.mapEquiv (θ)).toRingHom =
        (Gersten.branchResidueEquiv p).symm.toRingHom := by
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact (pointClosureResidueFieldEquiv_residue (z) (closurePointOfHeightOnePrime p)
    (specializes_iff_mem_closure.mp (H).1) c).trans
      ((Gersten.branchResidueEquiv p).symm_apply_apply (IsLocalRing.residue (R) c)).symm

theorem prime_fraction_square :
    letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (z))
      (pointClosurePoint (z) (specializes_iff_mem_closure.mp (H).1))
    (algebraMap (closureStalk (H)) (X.residueField (z))).comp (θ).toRingHom =
      (ε).toRingHom.comp (algebraMap (A) (Kappa p)) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (z))
    (pointClosurePoint (z) (specializes_iff_mem_closure.mp (H).1))
  exact RingHom.ext fun b =>
    (functionFieldIntegralComponentEquiv (z)).eq_symm_apply.mp
      (functionFieldIntegralComponentEquiv_symm_residueField_mapEquiv_algebraMap p b).symm

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
