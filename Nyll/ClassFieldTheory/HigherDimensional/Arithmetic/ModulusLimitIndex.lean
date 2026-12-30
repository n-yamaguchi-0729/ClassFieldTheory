/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianModulusCofinal

/-! # The directed system of finite boundary ideals of an arithmetic curve

The ordinary order is inclusion of ideals. We use its dual to index
inverse systems, so the product of two ideals gives a common refinement.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

/-- Nonzero ideals restricting to the unit ideal at each prime of the open. -/
abbrev BoundaryIdeal :=
  {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ ∀ v ∈ U, ¬ I ≤ v.asIdeal}

local notation "B" => BoundaryIdeal K U

/-- The trivial modulus, imposing no additional congruences. -/
def trivialBoundaryIdeal : B :=
  ⟨⊤, top_ne_bot, fun v _ h => v.isPrime.ne_top (top_unique h)⟩

instance boundaryIdealNonempty : Nonempty B := ⟨trivialBoundaryIdeal K U⟩

/-- The ideal of the sum of two effective boundary divisors. -/
def jointBoundaryIdeal (I J : B) : B :=
  ⟨I.val * J.val, mul_ne_zero I.property.1 J.property.1, fun v hv h =>
    (v.isPrime.mul_le.mp h).elim (I.property.2 v hv) (J.property.2 v hv)⟩

theorem jointBoundaryIdeal_le_left (I J : B) : jointBoundaryIdeal K U I J ≤ I :=
  Ideal.mul_le_left

theorem jointBoundaryIdeal_le_right (I J : B) : jointBoundaryIdeal K U I J ≤ J :=
  Ideal.mul_le_right

instance boundaryIdealDirected : IsDirectedOrder (B)ᵒᵈ := by
  constructor
  intro i j
  let I := OrderDual.ofDual i
  let J := OrderDual.ofDual j
  exact ⟨OrderDual.toDual (jointBoundaryIdeal K U I J),
    jointBoundaryIdeal_le_left K U I J, jointBoundaryIdeal_le_right K U I J⟩

variable [NumberField K]

/-- The local order of an admissible ideal vanishes on the open curve. -/
theorem boundaryIdeal_zero (I : B) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ U) :
    (rayModulus K I.val).finitePart v = 0 :=
  rayModulus_zero_on_open K U I.val I.property.1 I.property.2 v hv

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
