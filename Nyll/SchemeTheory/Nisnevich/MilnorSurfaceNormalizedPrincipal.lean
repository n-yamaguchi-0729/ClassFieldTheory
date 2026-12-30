/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalizedIdeal

/-! # Comparing branch congruences with normalized principal units

On an interior prime the normalized filtration at the induced depth is weaker
than the branch congruence. Adding the fixed conductor exponent to that depth
gives the reverse inclusion. For a proper modulus one may instead add the
conductor exponent to the power of the surface ideal. -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

open Modification

variable {R : Type u} [CommRing R] (J : Ideal R) (p : HeightOnePrime R)

theorem interior_pow (hp : ¬ J ≤ p.val.asIdeal) (r : ℕ) : ¬ J ^ r ≤ p.val.asIdeal := by
  intro h
  apply hp
  intro x hx
  exact p.val.isPrime.mem_of_pow_mem (n := r + 1) <| h <|
    Ideal.pow_le_pow_right r.le_succ (Ideal.pow_mem_pow hx (r + 1))

variable [HenselianLocalRing R]

/-- Principal units on the normalized branch, also for depth zero. -/
def normalizedPrincipal (n : ℕ) : AddSubgroup (Additive (Kappa p)ˣ) :=
  let := normalization_local p
  (DVR.principal (Kappa p) (maximalIdeal (Normalization p) ^ n)).toAddSubgroup

theorem normalizedPrincipal_antitone : Antitone (normalizedPrincipal p) := by
  let := normalization_local p
  intro n m h x hx
  exact DVR.principal_mono (Kappa p) (Ideal.pow_le_pow_right
    (I := maximalIdeal (Normalization p)) h) (show x.toMul ∈ _ from hx)

attribute [local instance] IsRegularLocalRing.isDomain

variable [IsRegularLocalRing R] [IsNagataRing R] (hdim : ringKrullDim R = 2)

include hdim

theorem branchPrincipal_le_normalizedPrincipal (hp : ¬ J ≤ p.val.asIdeal) :
    branchPrincipal J p ≤ normalizedPrincipal p (normalizedDepth J p) := by
  let := normalization_dvr p hdim
  intro x hx
  exact principal_le_extension (S := Normalization p) (Kappa p)
    (J.map (Ideal.Quotient.mk p.val.asIdeal)) (normalizedIdeal_ne_bot J p hp)
    (show x.toMul ∈ _ from hx)

theorem normalizedPrincipal_le_branchPrincipal (hp : ¬ J ≤ p.val.asIdeal)
    {n : ℕ} (hn : conductorDepth p + normalizedDepth J p ≤ n) :
    normalizedPrincipal p n ≤ branchPrincipal J p := by
  let := normalization_dvr p hdim
  let := normalization_localHom p
  intro x hx
  exact principal_pow_le (S := Normalization p) (Kappa p)
    (J.map (Ideal.Quotient.mk p.val.asIdeal)) (normalizedIdeal_ne_bot J p hp)
    (branchConductor_ne_bot p) hn (show x.toMul ∈ _ from hx)

theorem branchPrincipal_pow_le_normalizedPrincipal (hp : ¬ J ≤ p.val.asIdeal) (r : ℕ) :
    branchPrincipal (J ^ r) p ≤ normalizedPrincipal p (normalizedDepth J p * r) := by
  rw [← normalizedDepth_pow J p hdim hp]
  exact branchPrincipal_le_normalizedPrincipal _ p hdim (interior_pow J p hp r)

theorem normalizedPrincipal_le_branchPrincipal_pow (hp : ¬ J ≤ p.val.asIdeal) (r : ℕ) :
    normalizedPrincipal p (conductorDepth p + normalizedDepth J p * r) ≤
      branchPrincipal (J ^ r) p := by
  rw [← normalizedDepth_pow J p hdim hp]
  exact normalizedPrincipal_le_branchPrincipal _ p hdim (interior_pow J p hp r) le_rfl

theorem normalizedPrincipal_le_branchPrincipal_of_shift (hp : ¬ J ≤ p.val.asIdeal)
    (hJ : J ≠ ⊤) (r : ℕ) :
    normalizedPrincipal p (normalizedDepth (J ^ (r + conductorDepth p)) p) ≤
      branchPrincipal (J ^ r) p := by
  rw [normalizedDepth_pow J p hdim hp, mul_add, add_comm]
  apply le_trans _ (normalizedPrincipal_le_branchPrincipal_pow J p hdim hp r)
  exact normalizedPrincipal_antitone p
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (normalizedDepth_pos J p hdim hp hJ)) _)

end AlgebraicGeometry.RingMilnor.Surface
