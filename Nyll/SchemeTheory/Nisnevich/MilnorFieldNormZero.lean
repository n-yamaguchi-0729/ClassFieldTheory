/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormClosed
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormLow
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalization

/-! # Vanishing of the second boundary on residues of weight two -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open Stacks.Chow IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 2) {n : ℕ}

variable [IsNagataRing R]

theorem intEquiv_boundaryAt (p : HeightOnePrime R) (z : K (Kappa p) 1) :
    intEquiv (ResidueField R) (boundaryAt hdim p 0 z) = branchOrder hdim p (toUnits z) := by
  let : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let : Module.Finite (R ⧸ p.val.asIdeal) (Normalization p) := normalization_finite p
  have h (x : K (ResidueField (R ⧸ p.val.asIdeal)) 0) :
      intEquiv (ResidueField R) (map (branchResidueEquiv p).symm.toRingHom 0 x) =
        intEquiv (ResidueField (R ⧸ p.val.asIdeal)) x :=
    DFunLike.congr_fun (map_degreeZero (branchResidueEquiv p).symm.toRingHom) x
  rw [boundaryAt_apply, h, intEquiv_oneDimResidue]
  rfl

variable [IsDomain R] [IsIntegrallyClosed R]

theorem boundary_residues_zero (x : K (FractionRing R) 2) :
    boundary hdim 0 (residues R 0 x) = 0 := by
  apply (intEquiv (ResidueField R)).injective
  rw [map_zero, ← cycle_residues hdim x, cycle_eq_finsum, boundary_eq_finsum, AddEquiv.map_finsum]
  exact finsum_congr fun p => intEquiv_boundaryAt hdim p _

end AlgebraicGeometry.RingMilnor.Surface.Gersten
