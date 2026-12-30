/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductor
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation

/-! # An explicit conductor bound for principal units -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR IsDiscreteValuationRing

variable {R : Type u} [CommRing R] [IsLocalRing R] (S : Type u) [CommRing S]
    (F : Type u) [Field F] [Algebra R F] [Algebra S F] [Algebra R S] [IsScalarTower R S F]
    (I : Ideal R)

/-- The principal conductor ideal itself suffices in weight one. -/
theorem principal_le_of_carriesInto (hp : I ≠ ⊤) {c : R} (hc : CarriesInto S I c)
    {J : Ideal S} (hJ : J ≤ Ideal.span {algebraMap R S c}) :
    principal F J ≤ principal F I := by
  intro x hx
  obtain ⟨u, hu, he⟩ := (mem_principal F J x).mp hx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hJ hu)
  obtain ⟨r, hr, h⟩ := hc b
  have hv := unit_one_sub I hp (-r) (I.neg_mem hr)
  refine (mem_principal F I x).mpr ⟨hv.unit, ?_, ?_⟩
  · rw [hv.unit_spec, sub_neg_eq_add, add_sub_cancel_left]
    exact hr
  rw [hv.unit_spec, sub_neg_eq_add, IsScalarTower.algebraMap_apply R S F,
    map_add, map_one, h, ← hb, add_sub_cancel, he]

variable [IsDomain R] [IsDomain S] [IsDiscreteValuationRing S]
    [IsFractionRing R F] [IsFractionRing S F] [Module.Finite R S]

theorem exists_principal_le (hI : I ≠ ⊥) (hp : I ≠ ⊤) :
    ∃ N : ℕ, 0 < N ∧ principal F (maximalIdeal S ^ N) ≤ principal F I := by
  obtain ⟨c, hc0, hc⟩ := exists_conductor_inside S F I hI
  have hc' : algebraMap R S c ≠ 0 := by
    intro he
    apply hc0
    apply IsFractionRing.injective R F
    rw [IsScalarTower.algebraMap_apply R S F c, he, map_zero, map_zero]
  obtain ⟨π, hπ⟩ := exists_irreducible S
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible
    (show Ideal.span {algebraMap R S c} ≠ ⊥ by rwa [Ne, Ideal.span_singleton_eq_bot]) hπ
  refine ⟨n + 1, Nat.succ_pos n, principal_le_of_carriesInto S F I hp hc ?_⟩
  rw [hn, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
  exact Ideal.pow_le_pow_right n.le_succ

end Modification

end AlgebraicGeometry.RingMilnor
