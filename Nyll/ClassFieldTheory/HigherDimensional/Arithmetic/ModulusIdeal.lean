/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocal

/-! # Nonzero ideals and finite ray moduli

The product of the prescribed prime powers is inverse to the finite
part of the ray modulus. The order reverses because enlarging an ideal
weakens its congruence conditions.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

local notation "V" => HeightOneSpectrum (𝓞 K)

open RayClass ClassFieldTheory

/-- The nonzero ideal cut out by a finite list of local orders. -/
def modulusIdeal (m : FiniteModulus K) : Ideal (𝓞 K) :=
  ∏ v ∈ m.support, v.asIdeal ^ m v

theorem modulusIdeal_ne_bot (m : FiniteModulus K) : modulusIdeal K m ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot

@[simp]
theorem multiplicity_modulusIdeal (m : FiniteModulus K) (v : V) :
    multiplicity v.asIdeal (modulusIdeal K m) = m v := by
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [modulusIdeal, Finset.emultiplicity_prod v.prime, Finset.sum_eq_single v]
  · exact emultiplicity_pow_self_of_prime v.prime _
  · intro w _ hw
    apply emultiplicity_eq_zero.mpr
    intro hd
    have hvw := v.prime.dvd_of_dvd_pow hd
    rw [v.prime.dvd_prime_iff_associated w.prime, associated_iff_eq] at hvw
    exact hw (HeightOneSpectrum.ext hvw.symm)
  · intro hv
    rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    exact emultiplicity_of_one_right v.prime.not_isUnit

@[simp]
theorem rayModulus_modulusIdeal (m : FiniteModulus K) :
    rayModulus K (modulusIdeal K m) = Modulus.ofFinite m := by
  apply Modulus.ext
  · exact Finsupp.ext (multiplicity_modulusIdeal K m)
  · rfl

@[simp]
theorem modulusIdeal_rayModulus (hI : I ≠ ⊥) :
    modulusIdeal K (rayModulus K I).finitePart = I := by
  unfold modulusIdeal
  refine Eq.trans (finprod_eq_prod_of_mulSupport_subset
    (fun v : V => v.asIdeal ^ (rayModulus K I).finitePart v) ?_).symm
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity hI)
  intro v hv
  by_contra h
  apply hv
  change v.asIdeal ^ (rayModulus K I).finitePart v = 1
  rw [Finsupp.notMem_support_iff.mp h, pow_zero]

theorem modulusIdeal_le_prime_iff (m : FiniteModulus K) (v : V) :
    modulusIdeal K m ≤ v.asIdeal ↔ v ∈ m.support := by
  rw [← mem_rayModulus_support_iff K _ (modulusIdeal_ne_bot K m) v,
    rayModulus_modulusIdeal]
  rfl

theorem rayModulus_le_iff {J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    rayModulus K J ≤ rayModulus K I ↔ I ≤ J := by
  refine ⟨fun h => ?_, fun h => rayModulus_antitone K I h hI⟩
  have he : (rayModulus K (I ⊔ J)).finitePart = (rayModulus K J).finitePart := by
    ext v
    rw [rayModulus_finitePart, v.multiplicity_sup hI hJ]
    exact min_eq_right (h.1 v)
  have hh := congrArg (modulusIdeal K) he
  rw [modulusIdeal_rayModulus K _ (ne_bot_of_le_ne_bot hI le_sup_left),
    modulusIdeal_rayModulus K J hJ] at hh
  exact sup_eq_right.mp hh

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
