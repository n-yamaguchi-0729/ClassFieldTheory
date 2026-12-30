/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupTransfer
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormClosed

/-! # Individual contributions from normalized branches to a Gersten boundary -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

open Stacks.Normalization

attribute [local instance] valAlgebra valTower valFraction isLocalHom_algebraMap_localization

variable [IsLocalRing R] (hd : ringKrullDim R = 2) (p : HeightOnePrime R) (v : Vals p)

local notation "A" => BranchRing p
local notation "V" => ValRing p v
local notation "k" => ResidueField R

/-- Reduction of the valuation map on a branch. -/
def valResidue : ResidueField R →+* ResidueField V :=
  letI := toVal_local p v
  ResidueField.map (R := R) (S := V) (toVal p v)

include hd in
omit [IsDomain R] in
theorem finite_vals : Finite (Vals p) := by
  let : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  exact (normalizationDvrFamily A (Kappa p) (curveDimension hd p)).finite_index

omit [IsDomain R] [IsNoetherianRing R] in
theorem residue_toVal [IsLocalRing A] :
    valResidue p v =
      (algebraMap (ResidueField A) (ResidueField V)).comp (branchResidueEquiv p).toRingHom := by
  refine RingHom.ext fun a => ?_
  obtain ⟨r, rfl⟩ := residue_surjective a
  rfl

include hd in
omit [IsDomain R] in
theorem finite_toVal : (valResidue p v).Finite := by
  let : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  have hv : Module.Finite (ResidueField A) (ResidueField V) :=
    (normalizationDvrFamily A (Kappa p) (curveDimension hd p)).moduleFiniteResidueField v
  rw [residue_toVal]
  exact (RingHom.finite_algebraMap.mpr hv).comp
    (RingHom.Finite.of_surjective _ (branchResidueEquiv p).surjective)

/-- The residue on an individual branch, transferred to the residue field of the surface. -/
def branchTerm (n : ℕ) : K (Kappa p) (n + 1) →+ K k n :=
  letI := valDvr p v hd
  (transfer (valResidue p v) (finite_toVal hd p v) n).comp
    (tameResidue V (Kappa p) n)

omit [IsDomain R] in
theorem boundaryAt_eq_finsum {n : ℕ} (ht : NormTower.{u} n) (a : K (Kappa p) (n + 1)) :
    boundaryAt hd p n a = ∑ᶠ v : Vals p, branchTerm hd p v n a := by
  let : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let : Finite (Vals p) := finite_vals hd p
  let := Fintype.ofFinite (Vals p)
  rw [boundaryAt_apply, oneDimResidue_apply, finsum_eq_sum_of_fintype]
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change Vals p at v
  have hv : Module.Finite (ResidueField A) (ResidueField (ValRing p v)) :=
    (normalizationDvrFamily A (Kappa p) (curveDimension hd p)).moduleFiniteResidueField v
  have he : (branchResidueEquiv p).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (branchResidueEquiv p).surjective
  let := valDvr p v hd
  have hf := RingHom.finite_algebraMap.mpr hv
  let x := tameResidue (ValRing p v) (Kappa p) n a
  change RingMilnor.map _ n
    (fieldNorm (ResidueField A) (ResidueField (ValRing p v)) n x) =
      transfer _ (finite_toVal hd p v) n x
  rw [← transfer_equiv (branchResidueEquiv p) he, ← transfer_algebraMap hf,
    transfer_tower ht, transfer_congr (hf' := finite_toVal hd p v) (residue_toVal p v).symm]

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
