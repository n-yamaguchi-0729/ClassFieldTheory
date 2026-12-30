/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupFiber

/-! # Local rings along the exceptional line -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable [IsLocalRing R] (a : ParameterFlag R) (p : Ideal (Polynomial (ResidueField R)))
    [p.IsPrime]

local notation "k" => ResidueField R

/-- The point of the chart determined by a prime of the exceptional line. -/
abbrev above : Ideal (Chart a) := p.comap (fiberMap a)

/-- The local ring of the blown-up surface along the chosen affine chart. -/
abbrev Spot := Localization.AtPrime (above a p)

/-- The exceptional parameter in this local ring. -/
abbrev parameter : Spot a p := algebraMap R (Spot a p) a.t

/-- Restriction to the local ring of the exceptional line. -/
abbrev restrict : Spot a p →+* Localization.AtPrime p :=
  Localization.localRingHom (above a p) p (fiberMap a) rfl

theorem restrict_algebraMap (b : Chart a) :
    restrict a p (algebraMap (Chart a) (Spot a p) b) =
      algebraMap k[X] (Localization.AtPrime p) (fiberMap a b) :=
  Localization.localRingHom_to_map _ _ _ _ _

theorem restrict_base (r : R) :
    restrict a p (algebraMap R (Spot a p) r) =
      algebraMap k[X] (Localization.AtPrime p) (C (residue R r)) := by
  rw [IsScalarTower.algebraMap_apply R (Chart a) (Spot a p), restrict_algebraMap,
    fiberMap_algebraMap]

theorem primeCompl_map :
    (above a p).primeCompl.map (fiberMap a) = p.primeCompl := by
  refine SetLike.ext fun b => ?_
  constructor
  · rintro ⟨c, h, rfl⟩
    exact h
  · intro h
    obtain ⟨c, rfl⟩ := fiberMap_surjective a b
    exact ⟨c, h, rfl⟩

theorem restrict_surjective : Function.Surjective (restrict a p) := by
  intro b
  obtain ⟨u, ⟨v, hv⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl b
  obtain ⟨x, rfl⟩ := fiberMap_surjective a u
  obtain ⟨y, rfl⟩ := fiberMap_surjective a v
  exact ⟨IsLocalization.mk' (Spot a p) x (⟨y, hv⟩ : (above a p).primeCompl),
    Localization.localRingHom_mk' _ _ _ _ _ _⟩

theorem restrict_ker : (restrict a p).ker = Ideal.span {parameter a p} := by
  have e : (fiberMap a).ker = Ideal.span {exceptional a} := by
    refine Ideal.ext fun b => ?_
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, fiberMap_eq_zero]
  have h : (restrict a p).ker = (fiberMap a).ker.map (algebraMap (Chart a) (Spot a p)) :=
    IsLocalization.ker_map _ _ (primeCompl_map a p)
  rw [h, e, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x => Ideal.span {x})
    (IsScalarTower.algebraMap_apply R (Chart a) (Spot a p) a.t).symm

theorem parameter_mem : parameter a p ∈ maximalIdeal (Spot a p) := by
  rw [parameter, IsScalarTower.algebraMap_apply R (Chart a) (Spot a p),
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (above a p)]
  exact show fiberMap a (exceptional a) ∈ p from by rw [fiberMap_exceptional]; exact p.zero_mem

theorem parameter_dvd {r : R} (hr : r ∈ maximalIdeal R) :
    parameter a p ∣ algebraMap R (Spot a p) r := by
  rw [← Ideal.mem_span_singleton, ← restrict_ker, RingHom.mem_ker, restrict_base,
    (residue_eq_zero_iff _).mpr hr, map_zero, map_zero]

theorem base_local : IsLocalHom (algebraMap R (Spot a p)) := by
  refine IsLocalHom.mk fun r hr => ?_
  by_contra hn
  have hm := (maximalIdeal (Spot a p)).mem_of_dvd (parameter_dvd a p hn) (parameter_mem a p)
  exact (mem_nonunits_iff.mp hm) hr

theorem spot_nagata [IsNagataRing R] : IsNagataRing (Spot a p) :=
  isNagata_of_isLocalization (Chart a) (above a p).primeCompl (Spot a p) (chart_nagata a)

variable [UniqueFactorizationMonoid R]

attribute [local instance] chart_domain

theorem base_injective : Function.Injective (algebraMap R (Spot a p)) := by
  rw [IsScalarTower.algebraMap_eq R (Chart a) (Spot a p)]
  exact (IsLocalization.injective _ (above a p).primeCompl_le_nonZeroDivisors).comp
    (chart_injective a)

theorem parameter_ne_zero : parameter a p ≠ 0 := by
  intro h
  exact a.ht.ne_zero (base_injective a p (h.trans (map_zero _).symm))

theorem parameter_prime : Prime (parameter a p) := by
  rw [← Ideal.span_singleton_prime (parameter_ne_zero a p), ← restrict_ker]
  exact (restrict a p).ker_isPrime

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
