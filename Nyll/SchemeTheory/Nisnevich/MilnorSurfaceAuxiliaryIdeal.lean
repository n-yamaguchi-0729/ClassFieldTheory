/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceGermFamily
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReciprocityJets
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceMoving

/-! # Single-branch relations over a normal local ring

Choose a rational local parameter at one interior branch. It may have
extra zeros and poles. Passing to a deeper ideal kills their residues,
while the square of the modulus ensures the Milnor congruences even
where the chosen parameter is not a unit.
-/

@[expose] public section

noncomputable section

universe u v

open Stacks.Chow IsLocalRing
open IsDiscreteValuationRing (exists_irreducible)

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (J : Ideal R)

local notation "F" => FractionRing R

theorem exists_auxiliary_ideal (p : InteriorPrime J) (t : Fˣ) :
    ∃ L : Ideal R, ¬ L ≤ p.val.val.asIdeal ∧ L ≤ J ^ 2 ∧
      ∀ q ∈ nonUnitPrimes t, p.val ≠ q → L ≤ q.val.asIdeal := by
  let T := insert p.val (nonUnitPrimes t)
  let : Finite T := ((nonUnitPrimes_finite t).insert p.val).to_subtype
  obtain ⟨c, hc, hq⟩ := exists_separating_element (fun q : T => q.val) Subtype.val_injective
    ⟨p.val, Set.mem_insert _ _⟩
  refine ⟨J ^ 2 * Ideal.span {c}, ?_, Ideal.mul_le_left, fun q hq' hne => ?_⟩
  · rw [p.val.val.isPrime.mul_le, Ideal.span_singleton_le_iff_mem]
    exact not_or_intro (fun h => p.property (Ideal.IsPrime.le_of_pow_le h)) hc
  · refine Ideal.mul_le_right.trans ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact hq ⟨q, Set.mem_insert_of_mem _ hq'⟩ (fun h => hne (congrArg Subtype.val h.symm))

variable [IsIntegrallyClosed R]

attribute [local instance] dvr

theorem fieldPair_mem_modulusMap_of_square (t : Fˣ) (u : Rˣ) (hu : (u : R) - 1 ∈ J ^ 2) :
    fieldPair t (fractionUnit u.ne_zero) ∈ (modulusMap J 2).ker := by
  apply (mem_modulusMap_ker_iff J _).mpr
  intro q hq
  let I := J.map (algebraMap R (At q))
  have hle : I ≤ maximalIdeal (At q) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.val.asIdeal]
    exact Ideal.map_mono hq
  have hi := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle
  let w := Units.map (algebraMap R (At q)).toMonoidHom u
  have hw : DVR.unitInField (At q) F w = fractionUnit u.ne_zero :=
    Units.ext (IsScalarTower.algebraMap_apply R (At q) F (u : R)).symm
  have hj : (w : At q) - 1 ∈ maximalIdeal (At q) * I := by
    have h := Ideal.mem_map_of_mem (algebraMap R (At q)) hu
    rw [map_sub, map_one, pow_two, Ideal.map_mul] at h
    exact (Ideal.mul_le.mpr fun _ ha _ hb => Ideal.mul_mem_mul (hle ha) hb) h
  rw [fieldPair_eq]
  exact (QuotientAddGroup.eq_zero_iff _).mp
    (DVR.quotient_symbol_principal F I hi ![t, fractionUnit u.ne_zero] 1 w hj hw.symm)

variable [IsLocalRing R]

/-- No prime equation is required at the selected branch. -/
theorem exists_deep_single (p : InteriorPrime J) :
    ∃ L : Ideal R, ¬ L ≤ p.val.val.asIdeal ∧
      ∀ a ∈ branchPrincipal L p.val, putBranch J p a ∈ branchRelations J := by
  obtain ⟨π, hπ⟩ := exists_irreducible (At p.val)
  let t := DVR.uniformizer F hπ
  obtain ⟨L, hL, hJ, hq⟩ := exists_auxiliary_ideal J p t
  refine ⟨L, hL, fun a ha => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_congruent_lift L p.val ha
  refine (mem_branchRelations_iff J _).mpr
    ⟨_, fieldPair_mem_modulusMap_of_square J t u (hJ hu), ?_⟩
  apply congrArg (restrictResidues J)
  apply DFinsupp.ext
  intro q
  rw [residues_apply]
  by_cases e : p.val = q
  · subst q
    rw [single_apply, residueAt_fieldPair_unit p.val hπ, DVR.ord_uniformizer, one_smul]
  rw [single_apply_ne e]
  by_cases h : q ∈ nonUnitPrimes t
  · obtain ⟨ρ, hρ⟩ := exists_irreducible (At q)
    have he : germ q u (Ideal.notMem_of_isUnit _ u.isUnit) = 0 := by
      rw [germ_congr _ _ (Ideal.notMem_of_isUnit _ isUnit_one) (hq q h e hu)]
      apply Additive.toMul.injective
      apply Units.ext
      rw [germ_val, map_one]
      rfl
    rw [residueAt_fieldPair_unit q hρ, he, smul_zero]
  · exact residueAt_fieldPair_of_unit q h u

end AlgebraicGeometry.RingMilnor.Surface
