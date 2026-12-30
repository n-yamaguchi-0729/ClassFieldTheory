/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExact
public import Nyll.SchemeTheory.LocalGeometry.PuncturedSpectrum

/-! # Closed points of the punctured spectrum of a regular local surface

The height-one primes of the original ring are precisely the closed
points after removing the maximal ideal.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow TopologicalSpace

namespace AlgebraicGeometry.RingMilnor.Surface

open AlgebraicGeometry.Scheme

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)

include hdim

theorem maximal_height : (maximalIdeal R).height = 2 := by
  exact WithBot.coe_injective ((maximalIdeal_height_eq_ringKrullDim (R := R)).trans hdim)

theorem punctured_height_le (x : puncturedSpectrum R) : x.val.asIdeal.height ≤ 1 := by
  let : x.val.asIdeal.IsPrime := x.val.isPrime
  have hlt : x.val.asIdeal < maximalIdeal R :=
    (le_maximalIdeal_of_isPrime _).lt_of_ne fun h =>
      (mem_puncturedSpectrumOpen_iff R x.val).mp x.property (PrimeSpectrum.ext h)
  have h := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  rw [maximal_height hdim, ← one_add_one_eq_two] at h
  exact (ENat.lt_add_one_iff (by decide)).mp h

omit hdim in
private theorem punctured_specializes_iff (x y : puncturedSpectrum R) :
    x ⤳ y ↔ x.val.asIdeal ≤ y.val.asIdeal :=
  (subtype_specializes_iff x y).trans (PrimeSpectrum.le_iff_specializes x.val y.val).symm

theorem isClosed_of_height_one (x : puncturedSpectrum R) (hx : x.val.asIdeal.height = 1) :
    IsClosed ({x} : Set (puncturedSpectrum R)) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  let : x.val.asIdeal.IsPrime := x.val.isPrime
  have hle := (punctured_specializes_iff x y).mp (specializes_iff_mem_closure.mpr hy)
  exact Set.mem_singleton_iff.mpr (Subtype.ext (PrimeSpectrum.ext
    (Ideal.eq_of_le_of_height_le _ hle ((punctured_height_le hdim y).trans hx.ge)).symm))

theorem mem_punctured_of_height_one (p : HeightOnePrime R) : p.val ∈ puncturedSpectrumOpen R := by
  apply (mem_puncturedSpectrumOpen_iff R p.val).mpr
  intro h
  have e : p.val.asIdeal = maximalIdeal R := congrArg PrimeSpectrum.asIdeal h
  have hp := p.property
  rw [e, maximal_height hdim] at hp
  exact (by decide : (2 : ℕ∞) ≠ 1) hp

theorem height_one_of_closed (x : closedPoints (puncturedSpectrum R)) :
    x.val.val.asIdeal.height = 1 := by
  let : IsDomain R := IsRegularLocalRing.isDomain R
  refine le_antisymm (punctured_height_le hdim x.val) (Order.one_le_iff_ne_zero.mpr ?_)
  intro hzero
  have hbot : x.val.val.asIdeal = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hzero
  let p := (nonempty_parameterFlag hdim).some.branch
  let y : puncturedSpectrum R := ⟨p.val, mem_punctured_of_height_one hdim p⟩
  have hsp : x.val ⤳ y :=
    (punctured_specializes_iff _ _).mpr (hbot.le.trans bot_le)
  have hc : IsClosed ({x.val} : Set (puncturedSpectrum R)) := x.property
  have he : y = x.val := Set.mem_singleton_iff.mp (hc.closure_subset hsp.mem_closure)
  have hy : y.val.asIdeal.height = 1 := p.property
  rw [he, hzero] at hy
  exact zero_ne_one hy

/-- Identifying closed points of the punctured spectrum with height-one primes. -/
def puncturedPointEquiv : closedPoints (puncturedSpectrum R) ≃ HeightOnePrime R where
  toFun x := ⟨x.val.val, height_one_of_closed hdim x⟩
  invFun p := ⟨⟨p.val, mem_punctured_of_height_one hdim p⟩,
    isClosed_of_height_one hdim _ p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem puncturedPointEquiv_val (x : closedPoints (puncturedSpectrum R)) :
    (puncturedPointEquiv hdim x).val = x.val.val := rfl

end AlgebraicGeometry.RingMilnor.Surface
