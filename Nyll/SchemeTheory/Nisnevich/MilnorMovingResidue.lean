/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormUnit
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePair

/-! # Controlling the support of a symbol on a finite surface

A height-one prime need not be regular. We use the sum of the residues
of the branches over it. Placing a function equal to one along the
divisor in the first slot kills this sum even on a singular surface.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

omit [IsDomain T] [IsNoetherianRing T] in
theorem ringKrullDim_at : ringKrullDim (At p) = 1 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.val.asIdeal, p.property, WithBot.coe_one]

/-- The branch-summed residue at a prime divisor. -/
def divisorResidue (n : ℕ) : K F (n + 1) →+ K (Kappa p) n :=
  oneDimResidue (At p) F (ringKrullDim_at p) n

omit [IsNoetherianRing T] in
private theorem unit_of_notMem (hd : d ≠ 0) (hm : d ∉ p.val.asIdeal) :
    ∃ v : (At p)ˣ, DVR.unitInField (At p) F v = fractionUnit hd ∧
      residue (At p) (v : At p) = algebraMap T (Kappa p) d := by
  have hv := IsLocalization.map_units (At p) (⟨d, hm⟩ : p.val.asIdeal.primeCompl)
  exact ⟨hv.unit, Units.ext (IsScalarTower.algebraMap_apply T (At p) F d).symm,
    (IsScalarTower.algebraMap_apply T (At p) (Kappa p) d).symm⟩

theorem divisorResidue_of_sub_one_mem (hd : d ≠ 0) (h : d - 1 ∈ p.val.asIdeal)
    (z : K F (n + 1)) :
    divisorResidue p (n + 1) (prepend (fractionUnit hd) z) = 0 := by
  have he : algebraMap T (Kappa p) d = 1 := by
    have h' : algebraMap T (Kappa p) (d - 1) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr h
    rwa [map_sub, map_one, sub_eq_zero] at h'
  have hm : d ∉ p.val.asIdeal := fun h' =>
    one_ne_zero (he.symm.trans (Ideal.algebraMap_residueField_eq_zero.mpr h'))
  obtain ⟨v, hv, hr⟩ := unit_of_notMem p hd hm
  have hu : Units.map (residue (At p)).toMonoidHom v = 1 := Units.ext (hr.trans he)
  rw [divisorResidue, ← hv, oneDimResidue_prepend_unit, hu, prepend_one, neg_zero]

theorem divisorResidue_of_map (hd : d ≠ 0) (hm : d ∉ p.val.asIdeal)
    (z : K (At p) (n + 1)) :
    divisorResidue p (n + 1) (prepend (fractionUnit hd)
      (map (algebraMap (At p) F) (n + 1) z)) = 0 := by
  obtain ⟨v, hv, _⟩ := unit_of_notMem p hd hm
  rw [divisorResidue, ← hv, oneDimResidue_prepend_unit, oneDimResidue_map, map_zero, neg_zero]

end AlgebraicGeometry.RingMilnor.Surface.Moving
