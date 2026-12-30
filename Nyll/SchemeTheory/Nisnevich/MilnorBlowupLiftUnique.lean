/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupLift

/-! # Uniqueness of the center and of the lifted valuation -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable {V : Type u} [CommRing V] [IsDomain V] [IsLocalRing V]
    [IsLocalRing R] {u : R →+* V} {a : ParameterFlag R}

omit [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [IsLocalRing V] in
theorem Clears.ext {S : Type u} [CommRing S] {ι : R →+* S} {f g : S →+* V}
    (hc : Clears ι f.ker) (he : ∀ r, f (ι r) = g (ι r)) : f = g := by
  refine RingHom.ext fun b => ?_
  obtain ⟨x, y, hy, hxy⟩ := hc b
  apply mul_left_cancel₀ (show f (ι y) ≠ 0 from hy)
  rw [← map_mul, hxy, he, he, ← map_mul, hxy]

variable {p q : Ideal (Polynomial (ResidueField R))} [p.IsPrime] [q.IsPrime]

omit [IsDomain V] [IsLocalRing V] in
theorem lift_ratio {j : Spot a p →+* V} (h : ∀ r, j (algebraMap R (Spot a p) r) = u r) :
    u a.t * j (algebraMap (Chart a) (Spot a p) (ratio a)) = u a.s := by
  rw [← h, ← h, IsScalarTower.algebraMap_apply R (Chart a) (Spot a p) a.t,
    IsScalarTower.algebraMap_apply R (Chart a) (Spot a p) a.s, ← map_mul, ← map_mul]
  exact congrArg (fun b => j (algebraMap (Chart a) (Spot a p) b)) (ratio_spec a)

omit [IsDomain V] [IsLocalRing V] in
theorem hasLift_dvd (h : HasLift u (Spot a p)) : u a.t ∣ u a.s := by
  obtain ⟨j, _, e⟩ := h
  exact ⟨_, (lift_ratio e).symm⟩

omit [IsDomain V] [IsLocalRing V] in
theorem lift_parameter_ne_zero (hn : u a.t ≠ 0 ∨ u a.s ≠ 0)
    (h : HasLift u (Spot a p)) : u a.t ≠ 0 := by
  intro ht
  obtain ⟨b, e⟩ := hasLift_dvd h
  rw [ht, zero_mul] at e
  exact (hn.resolve_left (not_not.mpr ht)) e

omit [IsLocalRing V] in
theorem lift_unique (hn : u a.t ≠ 0 ∨ u a.s ≠ 0)
    {j l : Spot a p →+* V} [IsLocalHom j]
    (hj : ∀ r, j (algebraMap R (Spot a p) r) = u r)
    (hl : ∀ r, l (algebraMap R (Spot a p) r) = u r) : j = l := by
  have ht := lift_parameter_ne_zero hn (p := p) ⟨j, inferInstance, hj⟩
  have hq : parameter a p ∉ j.ker := by
    rw [RingHom.mem_ker, parameter, hj]
    exact ht
  let := RingHom.ker_isPrime j
  exact (clears_spot a p j.ker hq).ext fun r => (hj r).trans (hl r).symm

omit [IsDomain V] in
theorem above_eq_comap (j : Spot a p →+* V) [IsLocalHom j] :
    above a p = (maximalIdeal V).comap (j.comp (algebraMap (Chart a) (Spot a p))) := by
  rw [← Ideal.comap_comap, maximalIdeal_comap]
  exact (IsLocalization.AtPrime.under_maximalIdeal _ _).symm

theorem hasLift_unique (hn : u a.t ≠ 0 ∨ u a.s ≠ 0)
    (h : HasLift u (Spot a p)) (h' : HasLift u (Spot a q)) : p = q := by
  have ht := lift_parameter_ne_zero hn h
  obtain ⟨j, hj, ej⟩ := h
  obtain ⟨l, hl, el⟩ := h'
  apply Ideal.comap_injective_of_surjective _ (fiberMap_surjective a)
  rw [← show above a p = p.comap (fiberMap a) from rfl,
    ← show above a q = q.comap (fiberMap a) from rfl,
    above_eq_comap j, above_eq_comap l]
  have hh : exceptional a ∉ (j.comp (algebraMap (Chart a) (Spot a p))).ker := by
    rw [RingHom.mem_ker, RingHom.comp_apply, exceptional, ← IsScalarTower.algebraMap_apply, ej]
    exact ht
  let := RingHom.ker_isPrime (j.comp (algebraMap (Chart a) (Spot a p)))
  apply congrArg (fun f => (maximalIdeal V).comap f)
  apply (clears_chart a _ hh).ext
  intro r
  rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, ej, el]

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
