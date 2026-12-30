/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormUnit
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormZero
public import Nyll.SchemeTheory.Nisnevich.MilnorPrependNaturality

/-!
# The projection rule for the two successive surface residues

Each residue anticommutes with multiplication by a unit. The two signs
cancel, so zero of the two-step boundary persists after multiplication by
arbitrary units of the surface.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open Stacks.Chow IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 2) {n : ℕ}

local notation "r" => Units.map (RingHom.toMonoidHom (residue R))

theorem boundaryAt_prepend_unit (p : HeightOnePrime R) (u : Rˣ) (x : K (Kappa p) (n + 1)) :
    boundaryAt hdim p (n + 1) (prepend (Units.map (algebraMap R (Kappa p)).toMonoidHom u) x) =
      -prepend (r u) (boundaryAt hdim p n x) := by
  let : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let v := Units.map (Ideal.Quotient.mk p.val.asIdeal).toMonoidHom u
  let w := Units.map (residue (R ⧸ p.val.asIdeal)).toMonoidHom v
  have hu : Units.map (algebraMap R (Kappa p)).toMonoidHom u =
      DVR.unitInField (R ⧸ p.val.asIdeal) (Kappa p) v := rfl
  have hw : Units.map (branchResidueEquiv p).symm.toRingHom.toMonoidHom w = r u :=
    Units.ext ((branchResidueEquiv p).symm_apply_apply (residue R (u : R)))
  rw [boundaryAt_apply, boundaryAt_apply, hu, oneDimResidue_prepend_unit,
    map_neg, map_prepend, hw]

theorem boundaryAt_map (p : HeightOnePrime R) (x : K (R ⧸ p.val.asIdeal) (n + 1)) :
    boundaryAt hdim p n (map (algebraMap (R ⧸ p.val.asIdeal) (Kappa p)) (n + 1) x) = 0 := by
  let : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  rw [boundaryAt_apply, oneDimResidue_map, map_zero]

variable [IsDomain R] [IsIntegrallyClosed R]

local notation "F" => FractionRing R
local notation "U" => DVR.unitInField R F

attribute [local instance] dvr

omit [IsLocalRing R] in
theorem residueAt_prepend_unit (p : HeightOnePrime R) (u : Rˣ) (x : K F (n + 2)) :
    residueAt p (n + 1) (prepend (U u) x) =
      -prepend (Units.map (algebraMap R (Kappa p)).toMonoidHom u) (residueAt p n x) := by
  let a := Units.map (algebraMap R (At p)).toMonoidHom u
  have hu : U u = DVR.unitInField (At p) F a :=
    Units.ext (IsScalarTower.algebraMap_apply R (At p) F (u : R))
  have hv : DVR.residueUnit (At p) a = Units.map (algebraMap R (Kappa p)).toMonoidHom u :=
    Units.ext (IsScalarTower.algebraMap_apply R (At p) (Kappa p) (u : R)).symm
  rw [residueAt, hu, tameResidue_prepend_unit, hv]

theorem boundary_residues_prepend_unit (u : Rˣ) (x : K F (n + 2)) :
    boundary hdim (n + 1) (residues R (n + 1) (prepend (U u) x)) =
      prepend (r u) (boundary hdim n (residues R n x)) := by
  classical
  have hf : (Function.support fun p => boundaryAt hdim p n (residues R n x p)).Finite :=
    (residues R n x).support.finite_toSet.subset fun p hp =>
      DFinsupp.mem_support_iff.mpr fun he => hp (by simp only [he, map_zero])
  rw [boundary_eq_finsum, boundary_eq_finsum, AddMonoidHom.map_finsum _ hf]
  apply finsum_congr
  intro p
  rw [residues_apply, residueAt_prepend_unit, map_neg, boundaryAt_prepend_unit, neg_neg]
  rfl

end AlgebraicGeometry.RingMilnor.Surface.Gersten
