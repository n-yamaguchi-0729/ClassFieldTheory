/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenTripleInduction
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormProjection

/-! # Vanishing of the iterated residue of Milnor triples -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] [IsNagataRing R] [UniqueFactorizationMonoid R]
    (hdim : ringKrullDim R = 2)

/-- The height-one residues of a Milnor triple have total boundary zero at the closed point.
This permits arbitrary singularities on the prime divisors of the factorial surface. -/
theorem boundary_residues_one (a : K (FractionRing R) 3) :
    boundary hdim 1 (residues R 1 a) = 0 := by
  have h : (boundary hdim 1).comp (residues R 1) = 0 := by
    apply eq_zero_of_distinct_primes
    · intro u b
      rw [AddMonoidHom.comp_apply, boundary_residues_prepend_unit, boundary_residues_zero,
        map_zero]
    · intro x y z hx hy hz
      exact boundary_residues_triple hx hy hz hdim
  exact DFunLike.congr_fun h a

end AlgebraicGeometry.RingMilnor.Surface.Gersten
