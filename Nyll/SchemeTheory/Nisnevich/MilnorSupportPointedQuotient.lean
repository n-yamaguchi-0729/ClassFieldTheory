/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointedKernel

/-! # Invariance of relative fraction symbols under pointed DVR extensions

This invariance holds in all degrees, without hypotheses on the size
or characteristic of the residue field. Both sides use the actual
image of the integral congruence group.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

variable {R S F E : Type u} [CommRing R] [CommRing S] [Field F] [Field E]
    [Algebra R F] [Algebra S E] (f : R →+* S) (g : F →+* E)
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a)) (I : Ideal R)

/-- Extension of fraction symbols modulo the integral congruence. -/
def fractionCongruenceMap (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a)) (n : ℕ) :
    K F n ⧸ fractionCongruence F I n →+ K E n ⧸ fractionCongruence E (I.map f) n :=
  QuotientAddGroup.map _ _ (RingMilnor.map g n)
    (AddSubgroup.map_le_iff_le_comap.mp (map_fractionCongruence_le f g hc I n))

namespace DVR

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S E] [IsLocalHom f]
    (hm : (maximalIdeal R).map f = maximalIdeal S) (hs : Surjective (ResidueField.map f))
    (hI : I ≠ ⊥) (hp : I ≠ ⊤)

include hc hm hs hI hp in
theorem surjective_map_mod_fractionCongruence (n : ℕ) :
    Surjective ((QuotientAddGroup.mk' (fractionCongruence E (I.map f) n)).comp
      (RingMilnor.map g n)) := by
  let q := QuotientAddGroup.mk' (fractionCongruence E (I.map f) n)
  let H := (q.comp (RingMilnor.map g n)).range
  have hz : (QuotientAddGroup.mk' H).comp q = 0 := by
    refine RingMilnor.hom_ext (R := E) (n := n)
      (A := (K E n ⧸ fractionCongruence E (I.map f) n) ⧸ H)
      (f := (QuotientAddGroup.mk' H).comp q) (g := 0) ?_
    intro a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    choose b hb using fun i => exists_approx f g hc _ hm hs (depth_ne_bot I hI) (a i)
    refine ⟨symbol b, ?_⟩
    rw [AddMonoidHom.comp_apply, map_symbol]
    symm
    apply quotient_symbol_eq E _ (map_proper f I hm hp)
    intro i
    rw [← hm, ← Ideal.map_mul]
    exact hb i
  intro b
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (fractionCongruence E (I.map f) n) b
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun hz a)

include hc hm hs hI hp in
theorem fractionCongruenceMap_bijective (n : ℕ) :
    Bijective (fractionCongruenceMap f g I hc n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a h
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (fractionCongruence F I n) a
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      ((map_mem_fractionCongruence_iff f g hc I hm hs hI hp x).mp
        ((QuotientAddGroup.eq_zero_iff _).mp h))
  intro b
  obtain ⟨x, hx⟩ := surjective_map_mod_fractionCongruence f g hc I hm hs hI hp n b
  exact ⟨QuotientAddGroup.mk x, hx⟩

/-- The pointed, unramified comparison is induced by the field inclusion. -/
def fractionCongruenceEquiv (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a))
    (hm : (maximalIdeal R).map f = maximalIdeal S) (hs : Surjective (ResidueField.map f))
    (hI : I ≠ ⊥) (hp : I ≠ ⊤) (n : ℕ) :
    K F n ⧸ fractionCongruence F I n ≃+ K E n ⧸ fractionCongruence E (I.map f) n :=
  AddEquiv.ofBijective _ (fractionCongruenceMap_bijective f g hc I hm hs hI hp n)

theorem fractionCongruenceEquiv_mk {n : ℕ} (a : K F n) :
    fractionCongruenceEquiv f g I hc hm hs hI hp n (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (RingMilnor.map g n a) := rfl

end DVR

end AlgebraicGeometry.RingMilnor
