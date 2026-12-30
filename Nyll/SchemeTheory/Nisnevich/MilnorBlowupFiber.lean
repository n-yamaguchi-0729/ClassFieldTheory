/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupChart

/-! # The exceptional divisor of the chart is an affine line -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable [IsLocalRing R] (a : ParameterFlag R)

local notation "k" => ResidueField R

theorem t_mem : a.t ∈ maximalIdeal R := mem_nonunits_iff.mpr a.ht.not_isUnit

theorem s_mem : a.s ∈ maximalIdeal R := by
  rw [a.maximalIdeal_eq]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

theorem exceptional_dvd {r : R} (hr : r ∈ maximalIdeal R) :
    exceptional a ∣ algebraMap R (Chart a) r := by
  rw [a.maximalIdeal_eq, Submodule.mem_sup] at hr
  obtain ⟨b, hb, c, hc, rfl⟩ := hr
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hc
  rw [map_add, map_mul, map_mul, ← ratio_spec]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)

/-- Restriction to the exceptional affine line, with coordinate `s / t`. -/
def fiberMap : Chart a →+* k[X] :=
  AdjoinRoot.lift (C.comp (residue R)) X (by
    rw [relation, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, RingHom.comp_apply,
      RingHom.comp_apply, (residue_eq_zero_iff _).mpr (t_mem a),
      (residue_eq_zero_iff _).mpr (s_mem a), map_zero, zero_mul, sub_self])

theorem fiberMap_mk (p : R[X]) :
    fiberMap a (AdjoinRoot.mk (relation a) p) = p.map (residue R) :=
  AdjoinRoot.lift_mk _ p

theorem fiberMap_surjective : Function.Surjective (fiberMap a) := by
  intro p
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (residue R) residue_surjective p
  exact ⟨AdjoinRoot.mk _ q, fiberMap_mk a q⟩

theorem fiberMap_algebraMap (r : R) :
    fiberMap a (algebraMap R (Chart a) r) = C (residue R r) :=
  AdjoinRoot.lift_of _

theorem fiberMap_ratio : fiberMap a (ratio a) = X := AdjoinRoot.lift_root _

theorem fiberMap_exceptional : fiberMap a (exceptional a) = 0 := by
  rw [exceptional, fiberMap_algebraMap, (residue_eq_zero_iff _).mpr (t_mem a), map_zero]

theorem fiberMap_eq_zero (b : Chart a) : fiberMap a b = 0 ↔ exceptional a ∣ b := by
  constructor
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
    intro h
    rw [fiberMap_mk] at h
    rw [p.as_sum_support_C_mul_X_pow, map_sum]
    refine Finset.dvd_sum fun i _ => ?_
    rw [map_mul, AdjoinRoot.mk_C]
    refine dvd_mul_of_dvd_left (exceptional_dvd a ?_) _
    rw [← residue_eq_zero_iff, ← coeff_map, h, coeff_zero]
  · rintro ⟨b, rfl⟩
    rw [map_mul, fiberMap_exceptional, zero_mul]

theorem exceptional_prime : Prime (exceptional a) := by
  refine ⟨exceptional_ne_zero a, ?_, ?_⟩
  · exact fun h => not_isUnit_zero
      (show IsUnit (0 : k[X]) from fiberMap_exceptional a ▸ h.map (fiberMap a))
  · intro b c h
    rw [← fiberMap_eq_zero, map_mul, mul_eq_zero, fiberMap_eq_zero,
      fiberMap_eq_zero] at h
    exact h

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
