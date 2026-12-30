/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenResidue
public import Mathlib.RingTheory.LocalRing.Quotient

/-! # Dimension of the closed curve at a height-one prime in a local surface -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open Stacks.Chow IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 2)

include hdim in
theorem curveDimension (p : HeightOnePrime R) : ringKrullDim (R ⧸ p.val.asIdeal) = 1 := by
  let : IsLocalRing (R ⧸ p.val.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let : IsLocalHom (Ideal.Quotient.mk p.val.asIdeal) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  apply le_antisymm
  · simpa only [Nat.cast_one] using Ring.krullDimLE_iff.mp
      (krullDimLE_quotient_of_height_eq_one hdim p.val.asIdeal p.property)
  rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_one, WithBot.coe_le_coe,
    Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  intro h
  have e := maximalIdeal_comap (Ideal.Quotient.mk p.val.asIdeal)
  rw [h, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at e
  have htwo := maximalIdeal_height_eq_ringKrullDim (R := R)
  rw [← e, p.property, hdim, WithBot.coe_one] at htwo
  exact (by decide : (1 : WithBot ℕ∞) ≠ 2) htwo

end AlgebraicGeometry.RingMilnor.Surface.Gersten
