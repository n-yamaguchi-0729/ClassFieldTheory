/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceRelations
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation

/-! # Congruence relations on an integral prime divisor

A function congruent to one on a divisor lifts to a congruent unit of
the surface. Pairing that unit with a prime equation gives the function
as the only nontrivial residue and satisfies the prescribed congruences
at every other height-one prime.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R) (p : HeightOnePrime R)

/-- Principal units of the possibly singular local curve with the induced modulus. -/
def branchPrincipal : AddSubgroup (Additive (Kappa p)ˣ) :=
  (DVR.principal (Kappa p) (J.map (Ideal.Quotient.mk p.val.asIdeal))).toAddSubgroup

/-- Lift even on a singular branch, using only the locality of the quotient map. -/
theorem exists_congruent_lift [IsLocalRing R] {a : Additive (Kappa p)ˣ}
    (ha : a ∈ branchPrincipal J p) :
    ∃ (u : Rˣ) (_ : (u : R) - 1 ∈ J),
      a = germ p u (Ideal.notMem_of_isUnit _ u.isUnit) := by
  let π := Ideal.Quotient.mk p.val.asIdeal
  let : IsLocalHom π := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨b, hb, he⟩ := (DVR.mem_principal (Kappa p) (J.map π) a.toMul).mp ha
  obtain ⟨t, ht, ht'⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hb
  have hπ : π (t + 1) = b := by rw [map_add, map_one, ht', sub_add_cancel]
  have hu : IsUnit (t + 1) := isUnit_of_map_unit π _ (hπ.symm ▸ b.isUnit)
  refine ⟨hu.unit, ?_, Additive.toMul.injective (Units.ext ?_)⟩
  · rw [hu.unit_spec, add_sub_cancel_right]
    exact ht
  · rw [germ_val, hu.unit_spec, ← he, ← hπ]
    rfl

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

attribute [local instance] dvr

local notation "F" => FractionRing R

theorem pair_mem_fractionCongruence {x : R} (hx : x ≠ 0) (hm : x ∉ p.val.asIdeal)
    (u : Rˣ) (hu : (u : R) - 1 ∈ J) :
    pair hx u.ne_zero ∈ fractionCongruence F (J.map (algebraMap R (At p))) 2 := by
  obtain ⟨v, hv, _⟩ := local_fractionUnit p hx hm
  let w := Units.map (algebraMap R (At p)).toMonoidHom u
  have hw : DVR.unitInField (At p) F w = fractionUnit u.ne_zero :=
    Units.ext (IsScalarTower.algebraMap_apply R (At p) F (u : R)).symm
  have hj : (w : At p) - 1 ∈ J.map (algebraMap R (At p)) := by
    have h := Ideal.mem_map_of_mem (algebraMap R (At p)) hu
    rw [map_sub, map_one] at h
    exact h
  refine ⟨symbol ![v, w], symbol_mem_congruence _ _ 1 hj, ?_⟩
  rw [map_symbol, pair]
  apply congrArg symbol
  funext i
  fin_cases i
  · exact hv
  · exact hw

variable [IsLocalRing R] [UniqueFactorizationMonoid R]

/-- A congruent unit of the local curve is a single residue, with the
Milnor class congruent to zero at every other divisor. -/
theorem exists_single_of_branchPrincipal {a : Additive (Kappa p)ˣ}
    (ha : a ∈ branchPrincipal J p) :
    ∃ z : K F 2, residues R z = single p a ∧
      ∀ q : HeightOnePrime R, q ≠ p →
        z ∈ fractionCongruence F (J.map (algebraMap R (At q))) 2 := by
  obtain ⟨u, hu, rfl⟩ := exists_congruent_lift J p ha
  obtain ⟨x, hx, rfl⟩ := exists_primeDivisor p
  refine ⟨pair hx.ne_zero u.ne_zero, residues_pair_of_unit hx u.isUnit, ?_⟩
  intro q h
  exact pair_mem_fractionCongruence J q hx.ne_zero ((primeDivisor_ne_iff hx q).mp h.symm) u hu

end AlgebraicGeometry.RingMilnor.Surface
