/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupPoint
public import StacksFrontier.RingTheory.RegularLocalRing.Criteria

/-! # Regularity of the new local surface and its exceptional parameter -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable [IsLocalRing R] (a : ParameterFlag R) (p : Ideal (Polynomial (ResidueField R)))
    [p.IsPrime]

local notation "k" => ResidueField R

local notation "S" => Spot a p
local notation "D" => Localization.AtPrime p

/-- Modulo the exceptional parameter, the chart is the local ring of the affine line. -/
def exceptionalQuotient : (S ⧸ Ideal.span {parameter a p}) ≃+* D :=
  (Ideal.quotEquivOfEq (restrict_ker a p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (restrict_surjective a p))

theorem exceptionalQuotient_apply (b : S) :
    exceptionalQuotient a p (Ideal.Quotient.mk _ b) = restrict a p b := rfl

/-- At the same point the surface and the exceptional line have the same residue field. -/
def residueEquiv : ResidueField S ≃+* ResidueField D := by
  refine RingEquiv.ofBijective (ResidueField.map (restrict a p))
    ⟨(ResidueField.map _).injective, fun b => ?_⟩
  obtain ⟨c, rfl⟩ := residue_surjective b
  obtain ⟨s, rfl⟩ := restrict_surjective a p c
  exact ⟨residue S s, rfl⟩

theorem residueEquiv_apply (b : S) :
    residueEquiv a p (residue S b) = residue D (restrict a p b) := rfl

theorem residueEquiv_base (r : R) :
    residueEquiv a p (residue S (algebraMap R S r)) =
      residue D (algebraMap k[X] D (C (residue R r))) := by
  rw [residueEquiv_apply, restrict_base]

variable [IsDiscreteValuationRing (Localization.AtPrime p)]

theorem quotient_regular :
    IsRegularLocalRing (S ⧸ Ideal.span {parameter a p}) := by
  have hv : ∃ _ : IsDomain D, IsDiscreteValuationRing D := ⟨inferInstance, inferInstance⟩
  have h := ((isDiscreteValuationRing_tfae D).out 1 3).mp hv
  have := h.1
  exact IsRegularLocalRing.of_ringEquiv (exceptionalQuotient a p).symm

theorem quotient_dimension :
    ringKrullDim (S ⧸ Ideal.span {parameter a p}) = 1 :=
  (ringKrullDim_eq_of_ringEquiv (exceptionalQuotient a p)).trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one D)

variable [UniqueFactorizationMonoid R]

attribute [local instance] chart_domain

theorem spot_regular : IsRegularLocalRing S :=
  isRegularLocalRing_of_nonZeroDivisor S (parameter a p)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (parameter_ne_zero a p)) (quotient_regular a p)

theorem spot_dimension : ringKrullDim S = 2 := by
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (parameter_ne_zero a p)) (parameter_mem a p),
    quotient_dimension, one_add_one_eq_two]

theorem spot_factorial : UniqueFactorizationMonoid S := by
  have := spot_regular a p
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- The exceptional divisor through the chosen point. -/
abbrev linePrime : HeightOnePrime (Spot a p) := primeDivisor (parameter_prime a p)

theorem linePrime_dvr : IsDiscreteValuationRing (S ⧸ (linePrime a p).val.asIdeal) :=
  by
    obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae _).out 3 1).mp
      (And.intro (quotient_regular a p) (quotient_dimension a p))
    exact h

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
