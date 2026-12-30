/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingVertical
public import Nyll.SchemeTheory.RingTheory.RegularSectionPrime
public import Nyll.SchemeTheory.RingTheory.SectionEquations

/-! # The vertical support projects onto a regular curve -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

open IsRegularLocalRing

variable {S R E : Type u} [CommRing S] [IsDedekindDomain S] [CommRing R] [IsLocalRing R]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (i : S →+* T) (g : T →+* E) (hg : RingHom.ker g = p.val.asIdeal)
    (hi : ∀ a : S, g (i a) = algebraMap S E a)
    (f : R →+* T) (hf : f.IsIntegral)
    (s : Set R) (hs : RegularSection (Ideal.span s) 1)
    (he : Ideal.sectionEquations i g f s = ⊥)

include hg hi hf hs he in
omit [IsDomain T] in
/-- Every distinct vertical divisor meeting the graph contracts to the
regular curve cut out by the chosen coordinates. -/
theorem comap_incident (q : HeightOnePrime T) (hne : q ≠ p)
    (hv : q.val.asIdeal.comap i ≠ ⊥) (hc : ¬ IsCoprime p.val.asIdeal q.val.asIdeal) :
    Ideal.span s = q.val.asIdeal.comap f := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _
    (Ideal.isCoprime_iff_sup_eq.not.mp hc)
  obtain ⟨hp, hq⟩ := sup_le_iff.mp hle
  have hn : ¬ q.val.asIdeal.IsMaximal := by
    intro h
    have h' : p.val.asIdeal ≤ q.val.asIdeal := hp.trans (h.eq_of_le hm.ne_top hq).ge
    have eq := Ideal.eq_of_le_of_height_le p.val.asIdeal h'
      (q.property.le.trans p.property.ge)
    exact hne (Subtype.ext (PrimeSpectrum.ext eq.symm))
  have e : m.comap f = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf m)
  apply hs.eq_comap_of_integral f hf _ hn
  apply Ideal.span_le_comap_of_sectionEquations i g f s hi _ m hv hq (hg.le.trans hp) _
    (he.le.trans bot_le)
  intro x hx
  change x ∈ m.comap f
  rw [e]
  exact hs.le_maximalIdeal (Ideal.subset_span hx)

end AlgebraicGeometry.RingMilnor.Surface.Moving
