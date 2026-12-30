/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePair

/-! # Relations on the divisor summands from tame residues

A unit times a prime yields one summand. Two different prime divisors
yield two summands with opposite signs. Hence restriction of a unit
vanishes modulo residues, and the two intersection classes agree.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] {x y : R}

/-- A function supported on a single prime divisor. -/
def component (p : HeightOnePrime R) (x : R) (hx : x ∉ p.val.asIdeal) : Residues R :=
  single p (germ p x hx)

theorem component_congr (p : HeightOnePrime R) (hx : x ∉ p.val.asIdeal)
    (hy : y ∉ p.val.asIdeal) (h : x - y ∈ p.val.asIdeal) :
    component p x hx = component p y hy :=
  congrArg (single p) (germ_congr p hx hy h)

theorem component_mul (p : HeightOnePrime R) (hx : x ∉ p.val.asIdeal)
    (hy : y ∉ p.val.asIdeal) (h : x * y ∉ p.val.asIdeal) :
    component p (x * y) h = component p x hx + component p y hy := by
  rw [component, germ_mul p hx hy, map_add]
  rfl

@[simp]
theorem cycle_component [IsNoetherianRing R] (hdim : ringKrullDim R = 2)
    (p : HeightOnePrime R) (x : R) (hx : x ∉ p.val.asIdeal) :
    cycle hdim (component p x hx) = branchOrder hdim p (germ p x hx) :=
  cycle_single hdim _ _

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem residues_pair_of_unit (hx : Prime x) (hy : IsUnit y) :
    residues R (pair hx.ne_zero hy.ne_zero) =
      component (primeDivisor hx) y (Ideal.notMem_of_isUnit _ hy) := by
  apply DFinsupp.ext
  intro p
  rw [residues_apply, component]
  by_cases hp : primeDivisor hx = p
  · subst p
    rw [single_apply, residueAt_pair_of_prime hx]
  · rw [single_apply_ne hp]
    exact residueAt_pair_of_notMem p _ _ ((primeDivisor_ne_iff hx p).mp hp)
      (Ideal.notMem_of_isUnit _ hy)

theorem residues_pair_of_primes (hx : Prime x) (hy : Prime y)
    (h : primeDivisor hx ≠ primeDivisor hy) :
    residues R (pair hx.ne_zero hy.ne_zero) =
      component (primeDivisor hx) y ((primeDivisor_ne_iff hy _).mp h.symm) -
      component (primeDivisor hy) x ((primeDivisor_ne_iff hx _).mp h) := by
  apply DFinsupp.ext
  intro p
  rw [residues_apply, component, component, DFinsupp.sub_apply]
  by_cases hp : primeDivisor hx = p
  · subst p
    rw [single_apply, single_apply_ne h.symm, sub_zero, residueAt_pair_of_prime hx]
  by_cases hq : primeDivisor hy = p
  · subst p
    rw [single_apply, single_apply_ne h, zero_sub, pair_swap, map_neg,
      residueAt_pair_of_prime hy]
  rw [single_apply_ne hp, single_apply_ne hq, sub_zero]
  exact residueAt_pair_of_notMem p _ _ ((primeDivisor_ne_iff hx p).mp hp)
    ((primeDivisor_ne_iff hy p).mp hq)

variable {A : Type v} [AddCommGroup A] (φ : Residues R →+ A)
    (hφ : φ.comp (residues R) = 0)

include hφ

theorem component_unit [UniqueFactorizationMonoid R] (p : HeightOnePrime R)
    (hy : IsUnit y) (hm : y ∉ p.val.asIdeal) : φ (component p y hm) = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_primeDivisor p
  rw [← residues_pair_of_unit hx hy]
  exact DFunLike.congr_fun hφ _

/-- Intersection symmetry in any quotient killing the residues. -/
theorem component_symm (hx : Prime x) (hy : Prime y)
    (hm : y ∉ (primeDivisor hx).val.asIdeal) (hn : x ∉ (primeDivisor hy).val.asIdeal) :
    φ (component (primeDivisor hx) y hm) = φ (component (primeDivisor hy) x hn) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← residues_pair_of_primes hx hy ((primeDivisor_ne_iff hx _).mpr hn)]
  exact DFunLike.congr_fun hφ _

omit hφ in
/-- The two orders give the same local intersection multiplicity. -/
theorem branchOrder_symm [IsLocalRing R] (hdim : ringKrullDim R = 2)
    (hx : Prime x) (hy : Prime y)
    (hm : y ∉ (primeDivisor hx).val.asIdeal) (hn : x ∉ (primeDivisor hy).val.asIdeal) :
    branchOrder hdim _ (germ (primeDivisor hx) y hm) =
      branchOrder hdim _ (germ (primeDivisor hy) x hn) := by
  rw [← cycle_single, ← cycle_single]
  exact component_symm (cycle hdim) (cycle_comp_residues hdim) hx hy hm hn

end AlgebraicGeometry.RingMilnor.Surface
