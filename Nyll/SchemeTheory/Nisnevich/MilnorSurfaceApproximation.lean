/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDiagonal
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceResidue

/-! # Simultaneous Milnor approximation along height-one primes

In a normal Noetherian domain, different height-one primes induce
inequivalent discrete valuations. Hence positive-degree Milnor classes
in finitely many local congruence quotients can be lifted simultaneously.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R] (B : Set (HeightOnePrime R))
    (I : ∀ p : B, Ideal (At p.val))

local notation "F" => FractionRing R

/-- The diagonal homomorphism to the local Milnor quotients at the boundary. -/
def boundaryMap (n : ℕ) :
    K F n →+ ∀ p : B, K F n ⧸ fractionCongruence F (I p) n :=
  DVR.diagonal (fun p : B => At p.val) F I n

@[simp]
theorem boundaryMap_apply {n : ℕ} (a : K F n) (p : B) :
    boundaryMap B I n a p = QuotientAddGroup.mk' (fractionCongruence F (I p) n) a := rfl

theorem mem_boundaryMap_ker_iff {n : ℕ} (a : K F n) :
    a ∈ (boundaryMap B I n).ker ↔ ∀ p : B, a ∈ fractionCongruence F (I p) n := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun _ => QuotientAddGroup.eq_zero_iff _

variable [IsNoetherianRing R] [IsIntegrallyClosed R]

attribute [local instance] dvr

theorem valuation_lt_one_iff (p : HeightOnePrime R) (x : R) :
    (DVR.fractionDVF (At p) F).valuation (algebraMap R F x) < 1 ↔ x ∈ p.val.asIdeal := by
  rw [IsScalarTower.algebraMap_apply R (At p)]
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
    (IsDiscreteValuationRing.maximalIdeal (At p)) _).trans
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (At p) p.val.asIdeal x)

theorem pairwise_heightOne_valuations :
    Pairwise fun p q : HeightOnePrime R =>
      ¬ (DVR.fractionDVF (At p) F).valuation.IsEquiv (DVR.fractionDVF (At q) F).valuation := by
  intro p q hpq he
  apply hpq
  apply Subtype.ext
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro x
  exact (valuation_lt_one_iff p x).symm.trans
    (he.lt_one_iff_lt_one.trans (valuation_lt_one_iff q x))

variable [Finite B] (hI : ∀ p, I p ≠ ⊥)

include hI

/-- Simultaneous multiplicative approximation in the fraction field. -/
theorem exists_boundary_unit (a : B → (F)ˣ) :
    ∃ b : (F)ˣ, ∀ p : B, b / a p ∈ DVR.principal F (I p) :=
  DVR.exists_forall_div_mem_principal (fun p : B => At p.val) F
    (fun _ _ h => pairwise_heightOne_valuations (Subtype.val_injective.ne h)) I hI a

/-- A finite family of prescribed symbols can be represented by a single symbol. -/
theorem exists_boundary_symbol {n : ℕ} (a : B → Fin n → (F)ˣ) :
    ∃ b : Fin n → (F)ˣ, ∀ p : B,
      boundaryMap B I n (symbol b) p = boundaryMap B I n (symbol (a p)) p :=
  DVR.exists_diagonal_symbol (fun p : B => At p.val) F
    (fun _ _ h => pairwise_heightOne_valuations (Subtype.val_injective.ne h)) I hI a

/-- The boundary map is onto in every positive degree. -/
theorem boundaryMap_surjective (n : ℕ) : Function.Surjective (boundaryMap B I (n + 1)) :=
  DVR.diagonal_surjective (fun p : B => At p.val) F
    (fun _ _ h => pairwise_heightOne_valuations (Subtype.val_injective.ne h)) I hI n

end AlgebraicGeometry.RingMilnor.Surface
