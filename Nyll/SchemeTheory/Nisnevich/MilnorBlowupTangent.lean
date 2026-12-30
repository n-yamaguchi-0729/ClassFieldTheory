/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupLiftUnique
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupBranchTerms

/-! # The unique tangent direction of a normalized branch -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable {V : Type u} [CommRing V] [IsDomain V] [IsLocalRing V]
    [IsLocalRing R] (a : ParameterFlag R) (hd : ringKrullDim R = 2)

local notation "k" => ResidueField R

omit [IsLocalRing V] in
theorem not_dvd_of_infinite {u : R →+* V} (hn : u a.t ≠ 0 ∨ u a.s ≠ 0)
    (h : HasLift u (Site a hd none)) : ¬u a.t ∣ u a.s := by
  let b := reverse a hd
  let p : Ideal (Polynomial k) := pointIdeal none
  have hs : u a.s ≠ 0 := lift_parameter_ne_zero (a := b) (p := p) hn.symm h
  obtain ⟨j, hj, e⟩ := h
  have hr : ratio b ∈ above b p := by
    change fiberMap b (ratio b) ∈ p
    rw [fiberMap_ratio]
    exact Ideal.mem_span_singleton_self _
  let y := algebraMap (Chart b) (Spot b p) (ratio b)
  have hy : y ∈ maximalIdeal (Spot b p) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (above b p) _).mpr hr
  have he : u a.s * j y = u a.t := lift_ratio (a := b) (p := p) e
  rw [← he, mul_dvd_left_iff_isUnit hs]
  exact fun h => (mem_nonunits_iff.mp hy) (hj.map_nonunit y h)

theorem site_unique {u : R →+* V} (hn : u a.t ≠ 0 ∨ u a.s ≠ 0)
    {i l : Index k} (hi : HasLift u (Site a hd i)) (hl : HasLift u (Site a hd l)) :
    i = l := by
  cases i <;> cases l
  · rfl
  · exact (not_dvd_of_infinite a hd hn hi (hasLift_dvd hl)).elim
  · exact (not_dvd_of_infinite a hd hn hl (hasLift_dvd hi)).elim
  · exact congrArg some (pointIdeal_some_injective (hasLift_unique hn hi hl))

omit [IsDomain V] in
theorem site_exists (u : R →+* V) [IsLocalHom u]
    (ht : ∀ x y : V, x ∣ y ∨ y ∣ x)
    {f : k →+* ResidueField V} (hu : f.Finite)
    (h : ∀ r, f (residue R r) = residue V (u r)) :
    ∃ i : Index k, HasLift u (Site a hd i) := by
  have hf : f = ResidueField.map u := by
    refine RingHom.ext fun z => ?_
    obtain ⟨r, rfl⟩ := residue_surjective z
    exact h r
  subst f
  by_cases hdvd : u a.t ∣ u a.s
  · obtain ⟨q, hq⟩ := hasLift_affine u a hd hu hdvd
    exact ⟨some q, hq⟩
  obtain ⟨x, hx⟩ := (ht _ _).resolve_left hdvd
  refine ⟨none, hasLift_infinity u a hd x hx (mem_nonunits_iff.mpr fun h => hdvd ?_)⟩
  rw [hx, h.mul_right_dvd]

variable (p : HeightOnePrime R) (v : Vals p)

include hd in
theorem toVal_pair_ne_zero : toVal p v a.t ≠ 0 ∨ toVal p v a.s ≠ 0 := by
  by_contra! h
  have hm : maximalIdeal R ≤ p.val.asIdeal := by
    rw [a.maximalIdeal_eq, ← toVal_ker p v]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h.2)
      ((Ideal.span_singleton_le_iff_mem _).mpr h.1)
  have he := (le_maximalIdeal_of_isPrime _).antisymm hm
  have ht := p.property
  rw [he, ← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim, hd] at ht
  exact (by decide : (2 : WithBot ℕ∞) ≠ ↑(1 : ℕ∞)) ht

include hd in
omit [IsDomain R] in
theorem val_total (x y : ValRing p v) : x ∣ y ∨ y ∣ x := by
  let := valDvr p v hd
  exact ValuationRing.dvd_total _ _

omit [IsDomain R] [IsNoetherianRing R] in
theorem valResidue_eq [IsLocalHom (toVal p v)] :
    valResidue p v = ResidueField.map (R := R) (S := ValRing p v) (toVal p v) := rfl

/-- Every normalized branch has a unique center on the exceptional line. -/
theorem exists_unique_site :
    ∃! i : Index k, HasLift (toVal p v) (Site a hd i) := by
  let := toVal_local p v
  obtain ⟨i, hi⟩ := site_exists (V := ValRing p v) a hd (toVal p v)
    (val_total hd p v) (f := valResidue p v) (finite_toVal hd p v) (fun _ => rfl)
  exact ⟨i, hi, fun j hj => site_unique (V := ValRing p v) a hd
    (toVal_pair_ne_zero a hd p v) hj hi⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
