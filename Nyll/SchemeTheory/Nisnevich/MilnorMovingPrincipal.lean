/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingResidue
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # The residue along a principal prime on an integral surface -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

omit [IsDomain T] [IsNoetherianRing T] in
private theorem maximalIdeal_at (h : Ideal.span {d} = p.val.asIdeal) :
    maximalIdeal (At p) = Ideal.span {algebraMap T (At p) d} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.val.asIdeal]
  exact (congrArg (Ideal.map (algebraMap T (At p))) h.symm).trans
    (by rw [Ideal.map_span, Set.image_singleton])

theorem dvr_of_principal (h : Ideal.span {d} = p.val.asIdeal) :
    IsDiscreteValuationRing (At p) := by
  have hn : ¬ IsField (At p) := fun e =>
    zero_ne_one ((ringKrullDim_eq_zero_of_isField e).symm.trans (ringKrullDim_at p))
  exact ((IsDiscreteValuationRing.TFAE (At p) hn).out 5 1).mp
    (show (maximalIdeal (At p)).IsPrincipal from ⟨⟨_, maximalIdeal_at p h⟩⟩)

/-- The symbol with the prime equation first recovers the chosen class
on the divisor. No regularity away from the divisor is needed. -/
theorem divisorResidue_principal (hd : d ≠ 0) (h : Ideal.span {d} = p.val.asIdeal)
    (z : K (At p) n) :
    divisorResidue p n (prepend (fractionUnit hd) (map (algebraMap (At p) F) n z)) =
      map (residue (At p)) n z := by
  let := dvr_of_principal p h
  have hi : Irreducible (algebraMap T (At p) d) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (maximalIdeal_at p h)
  have he : fractionUnit hd = DVR.uniformizer F hi :=
    Units.ext (IsScalarTower.algebraMap_apply T (At p) F d)
  rw [divisorResidue, oneDimResidue_eq_tameResidue, he, tameResidue_uniformizer_map]

end AlgebraicGeometry.RingMilnor.Surface.Moving
