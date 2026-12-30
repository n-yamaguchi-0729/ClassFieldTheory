/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingSupport
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Vertical primes over a discrete valuation ring -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

variable {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    {S : Type u} [CommRing S] [IsDomain S] [Algebra D S] [Algebra.IsIntegral D S]
    (i : S →+* T)

omit [IsDomain T] [IsNoetherianRing T] in
theorem vertical_under (h : p.val.asIdeal.comap i ≠ ⊥) :
    (p.val.asIdeal.comap i).under D = maximalIdeal D := by
  have hm := Ideal.isMaximal_of_isPrime_of_ne_bot _ (Ideal.under_ne_bot D h)
  exact eq_maximalIdeal hm

/-- Only finitely many height-one points lie over the special fibre,
even if the surface is not flat over its horizontal section. -/
theorem finite_vertical {π : D} (hπ : π ∈ maximalIdeal D) (hn : i (algebraMap D S π) ≠ 0) :
    {q : HeightOnePrime T | q.val.asIdeal.comap i ≠ ⊥}.Finite := by
  apply (finite_heightOnePrime_mem (mem_nonZeroDivisors_of_ne_zero hn)).subset
  intro q hq
  change π ∈ (q.val.asIdeal.comap i).under D
  rw [vertical_under q i hq]
  exact hπ

end AlgebraicGeometry.RingMilnor.Surface.Moving
