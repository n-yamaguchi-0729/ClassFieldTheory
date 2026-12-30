/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingPrincipal
public import Nyll.SchemeTheory.RingTheory.SemilocalGenerator

/-! # An equation of the section avoiding every disjoint vertical divisor -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

variable [Finite (MaximalSpectrum T)]

omit [IsNoetherianRing T] in
theorem exists_equation (h : ∀ (m : Ideal T) [m.IsMaximal],
    (p.val.asIdeal.map (algebraMap T (Localization.AtPrime m))).IsPrincipal)
    {V : Set (HeightOnePrime T)} (hv : V.Finite) :
    ∃ d : T, d ≠ 0 ∧ Ideal.span {d} = p.val.asIdeal ∧ ∀ q ∈ V,
      IsCoprime p.val.asIdeal q.val.asIdeal → d - 1 ∈ q.val.asIdeal := by
  classical
  let s := hv.toFinset.filter (fun q => IsCoprime p.val.asIdeal q.val.asIdeal)
  have he (q : HeightOnePrime T) (hq : q ∈ s) : IsCoprime p.val.asIdeal q.val.asIdeal :=
    (Finset.mem_filter.mp hq).2
  obtain ⟨d, hd, hu⟩ := Ideal.exists_generator_congruent h (Ideal.isCoprime_biInf he)
  refine ⟨d, ?_, hd, fun q hq hc => ?_⟩
  · rintro rfl
    exact Ideal.ne_bot_of_height_eq_one p.property (hd.symm.trans Ideal.span_singleton_zero)
  · simp only [Submodule.mem_iInf] at hu
    exact hu q (Finset.mem_filter.mpr ⟨hv.mem_toFinset.mpr hq, hc⟩)

end AlgebraicGeometry.RingMilnor.Surface.Moving
