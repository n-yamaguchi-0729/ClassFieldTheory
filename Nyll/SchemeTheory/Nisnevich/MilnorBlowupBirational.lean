/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupPoint

/-! # Clearing denominators away from a chosen prime -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable {S : Type u} [CommRing S] {f : R →+* S} {Q : Ideal S}

/-- Every element of the bigger ring can be expressed with a denominator avoiding `Q`. -/
def Clears {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (Q : Ideal S) : Prop :=
  ∀ b : S, ∃ x y : R, f y ∉ Q ∧ f y * b = f x

namespace Clears

variable (h : Clears f Q)

include h

omit [IsDomain R] [IsNoetherianRing R] in
theorem local_surjective {P : Ideal R} [P.IsPrime] [Q.IsPrime] (e : P = Q.comap f) :
    Function.Surjective (Localization.localRingHom P Q f e) := by
  intro z
  obtain ⟨u, v, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl z
  obtain ⟨x, y, hy, he⟩ := h u
  obtain ⟨s, t, ht, hg⟩ := h v
  have hs : f s ∉ Q := by
    rw [← hg]
    exact Q.primeCompl.mul_mem ht v.property
  have hys : y * s ∈ P.primeCompl := by
    change y * s ∉ P
    rw [e]
    change f (y * s) ∉ Q
    rw [map_mul]
    exact Q.primeCompl.mul_mem hy hs
  refine ⟨IsLocalization.mk' (Localization.AtPrime P) (x * t) ⟨y * s, hys⟩, ?_⟩
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq]
  apply congrArg (algebraMap S (Localization.AtPrime Q))
  change v.val * f (x * t) = f (y * s) * u
  rw [map_mul, map_mul, ← he, ← hg]
  ac_rfl

omit [IsDomain R] [IsNoetherianRing R] in
theorem prime_unique {J : Ideal S} [Q.IsPrime] [J.IsPrime]
    (e : J.comap f = Q.comap f) : J = Q := by
  refine Ideal.ext fun b => ?_
  obtain ⟨x, y, hy, he⟩ := h b
  have eh (r : R) : f r ∈ J ↔ f r ∈ Q := SetLike.ext_iff.mp e r
  have hy' := (eh y).not.mpr hy
  constructor
  · intro hb
    refine ((inferInstance : Q.IsPrime).mem_or_mem ?_).resolve_left hy
    rw [he, ← eh, ← he]
    exact J.mul_mem_left _ hb
  · intro hb
    refine ((inferInstance : J.IsPrime).mem_or_mem ?_).resolve_left hy'
    rw [he, eh, ← he]
    exact Q.mul_mem_left _ hb

variable [IsDomain S]

omit [IsDomain R] [IsNoetherianRing R] in
theorem local_bijective {P : Ideal R} [P.IsPrime] [Q.IsPrime]
    (hf : Function.Injective f) (e : P = Q.comap f) :
    Function.Bijective (Localization.localRingHom P Q f e) := by
  refine ⟨IsLocalization.injective_of_map_algebraMap_zero (M := P.primeCompl)
    (Localization.AtPrime P) _ ?_,
    h.local_surjective e⟩
  intro x hx
  rw [Localization.localRingHom_to_map,
    IsLocalization.to_map_eq_zero_iff _ Q.primeCompl_le_nonZeroDivisors,
    map_eq_zero_iff _ hf] at hx
  rw [hx, map_zero]

omit [IsDomain R] [IsNoetherianRing R] in
theorem height [Q.IsPrime] (hf : Function.Injective f) : (Q.comap f).height = Q.height := by
  have he := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _
    (h.local_bijective hf rfl))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.comap f),
    IsLocalization.AtPrime.ringKrullDim_eq_height Q] at he
  exact WithBot.coe_injective he

end Clears

variable [IsLocalRing R] (a : ParameterFlag R) (p : Ideal (Polynomial (ResidueField R)))
    [p.IsPrime]

local notation "B" => Chart a
local notation "T" => Spot a p
local notation "ι" => algebraMap R (Spot a p)

omit [IsLocalRing R] in
/-- Off the exceptional divisor the affine chart just clears powers of `t`. -/
theorem clears_chart (Q : Ideal (Chart a)) [Q.IsPrime] (hq : exceptional a ∉ Q) :
    Clears (algebraMap R (Chart a)) Q := by
  intro b
  obtain ⟨n, u, h⟩ := chart_clear a b
  refine ⟨u, a.t ^ n, ?_, ?_⟩
  · rw [map_pow]
    exact Q.primeCompl.pow_mem hq n
  · rw [map_pow]
    exact h

/-- The map to a localization clears denominators at every prime of the localization. -/
theorem clears_localization (Q : Ideal (Spot a p)) [Q.IsPrime] : Clears (algebraMap B T) Q := by
  intro b
  obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq (above a p).primeCompl b
  exact ⟨x, y, fun h => (inferInstance : Q.IsPrime).ne_top
    (Q.eq_top_of_isUnit_mem h (IsLocalization.map_units T y)),
    (mul_comm _ _).trans (IsLocalization.mk'_spec _ _ _)⟩

/-- Localizing a chart still clears denominators at any nonexceptional prime. -/
theorem clears_spot (Q : Ideal (Spot a p)) [Q.IsPrime] (hq : parameter a p ∉ Q) :
    Clears ι Q := by
  intro b
  obtain ⟨c, d, hd, he⟩ := clears_localization a p Q b
  obtain ⟨n, u, e⟩ := chart_clear a c
  obtain ⟨m, v, g⟩ := chart_clear a d
  let j := algebraMap B T
  have ec : parameter a p ^ n * j c = ι u := by
    rw [IsScalarTower.algebraMap_apply R B T u, ← e, map_mul, map_pow,
      exceptional, ← IsScalarTower.algebraMap_apply R B T]
  have ed : parameter a p ^ m * j d = ι v := by
    rw [IsScalarTower.algebraMap_apply R B T v, ← g, map_mul, map_pow,
      exceptional, ← IsScalarTower.algebraMap_apply R B T]
  refine ⟨a.t ^ m * u, a.t ^ n * v, ?_, ?_⟩
  · rw [map_mul, map_pow, ← ed]
    exact Q.primeCompl.mul_mem (Q.primeCompl.pow_mem hq n)
      (Q.primeCompl.mul_mem (Q.primeCompl.pow_mem hq m) hd)
  · rw [map_mul, map_mul, map_pow, map_pow, ← ed, ← ec]
    change parameter a p ^ n * (parameter a p ^ m * j d) * b =
      parameter a p ^ m * (parameter a p ^ n * j c)
    change j d * b = j c at he
    rw [← he]
    ac_rfl

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
