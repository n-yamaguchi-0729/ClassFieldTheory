/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormDimension
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenRegular

/-!
# The second Gersten boundary on a local surface

At a height-one prime normalize the local curve and sum the transferred
residues. On a regular parameter divisor this reduces to the ordinary
tame residue. The latter computation gives surjectivity.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open Stacks.Chow IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 2) {n : ℕ}

/-- Contribution from a curve, using its one-dimensional local ring. -/
def boundaryAt (p : HeightOnePrime R) (n : ℕ) :
    K (Kappa p) (n + 1) →+ K (ResidueField R) n :=
  letI : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  (map (branchResidueEquiv p).symm.toRingHom n).comp
    (oneDimResidue (R ⧸ p.val.asIdeal) (Kappa p) (curveDimension hdim p) n)

theorem boundaryAt_apply (p : HeightOnePrime R) [IsLocalRing (R ⧸ p.val.asIdeal)]
    (a : K (Kappa p) (n + 1)) :
    boundaryAt hdim p n a = map (branchResidueEquiv p).symm.toRingHom n
      (oneDimResidue (R ⧸ p.val.asIdeal) (Kappa p) (curveDimension hdim p) n a) := rfl

/-- The sum over all curves through the closed point, in target weight `n`. -/
def boundary (n : ℕ) : Residues R n →+ K (ResidueField R) n := by
  classical
  exact DFinsupp.sumAddHom (fun p => boundaryAt hdim p n)

theorem boundary_single (p : HeightOnePrime R) (a : K (Kappa p) (n + 1)) :
    boundary hdim n (single p n a) = boundaryAt hdim p n a := by
  classical
  exact DFinsupp.sumAddHom_single (fun q => boundaryAt hdim q n) p a

theorem boundary_eq_finsum (x : Residues R n) :
    boundary hdim n x = ∑ᶠ p : HeightOnePrime R, boundaryAt hdim p n (x p) := by
  classical
  rw [boundary, DFinsupp.sumAddHom_apply]
  symm
  refine finsum_eq_sum_of_support_subset _ (s := x.support) ?_
  intro p hp
  apply DFinsupp.mem_support_iff.mpr
  intro h
  exact hp (by simp only [h, map_zero])

theorem boundaryAt_of_dvr (p : HeightOnePrime R)
    [IsDiscreteValuationRing (R ⧸ p.val.asIdeal)] (a : K (Kappa p) (n + 1)) :
    boundaryAt hdim p n a = map (branchResidueEquiv p).symm.toRingHom n
      (tameResidue (R ⧸ p.val.asIdeal) (Kappa p) n a) := by
  rw [boundaryAt_apply, oneDimResidue_eq_tameResidue]

variable [IsDomain R] (f : ParameterFlag R)

theorem boundary_single_parameterFlag (z : K (Kappa f.branch) (n + 1)) :
    boundary hdim n (single f.branch n z) = regularBoundary f n z := by
  let := f.dvr
  exact (boundary_single hdim _ z).trans (boundaryAt_of_dvr hdim _ z)

include f in
theorem boundary_surjective (n : ℕ) : Function.Surjective (boundary hdim n) := by
  intro a
  obtain ⟨b, rfl⟩ := regularBoundary_surjective f n a
  exact ⟨single f.branch n b, boundary_single_parameterFlag hdim f b⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten
