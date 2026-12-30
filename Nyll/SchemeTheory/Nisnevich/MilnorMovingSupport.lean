/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingEquation
public import Nyll.SchemeTheory.Nisnevich.MilnorMovingSection

/-! # Moving one horizontal coefficient onto the incident vertical curves -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

open scoped nonZeroDivisors

variable {S : Type u} [CommRing S] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    (i : S →+* T) (hp : p.val.asIdeal.comap i = ⊥)

variable {E} (g : T →+* E) (hg : RingHom.ker g = p.val.asIdeal)
    (hs : ∀ a : S, g (i a) = algebraMap S E a)

variable [Finite (MaximalSpectrum T)]
    (j : E →+* FractionRing T)
    (hj : ∀ a : S, j (algebraMap S E a) = algebraMap T (FractionRing T) (i a))

include hg hs hj in
/-- Move a symbol on a section to the vertical curves which actually meet
that section. Other horizontal curves and all disjoint curves have zero
coefficient. The surface can be singular off the section. -/
theorem exists_residues_on_incident
    (h : ∀ (m : Ideal T) [m.IsMaximal],
      (p.val.asIdeal.map (algebraMap T (Localization.AtPrime m))).IsPrincipal)
    (hv : {q : HeightOnePrime T | q.val.asIdeal.comap i ≠ ⊥}.Finite)
    (z : K (Kappa p) (n + 1)) :
    ∃ b : K F (n + 2), divisorResidue p (n + 1) b = z ∧
      ∀ q : HeightOnePrime T, q ≠ p → divisorResidue q (n + 1) b ≠ 0 →
        q.val.asIdeal.comap i ≠ ⊥ ∧ ¬ IsCoprime p.val.asIdeal q.val.asIdeal := by
  obtain ⟨d, hd, he, hu⟩ := exists_equation p h hv
  obtain ⟨a, ha⟩ := exists_section_lift p i g hg hs j hj hd he z
  refine ⟨_, ha, fun q hq hne => ?_⟩
  have hmem : d ∉ q.val.asIdeal := by
    have hpr : Prime d :=
      (Ideal.span_singleton_prime hd).mp (he.symm ▸ p.val.isPrime)
    have hp' : primeDivisor hpr = p :=
      Subtype.ext (PrimeSpectrum.ext he)
    exact (primeDivisor_ne_iff hpr q).mp (hp'.trans_ne hq.symm)
  have hn : q.val.asIdeal.comap i ≠ ⊥ := fun e =>
    hne (divisorResidue_horizontal q i e j hj hd hmem a)
  exact ⟨hn, fun hc => hne (divisorResidue_of_sub_one_mem q hd (hu q hn hc) _)⟩

end AlgebraicGeometry.RingMilnor.Surface.Moving
