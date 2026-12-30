/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedDimension
public import Nyll.SchemeTheory.Nisnevich.CurveSource
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Punctured spectra of two-dimensional local rings

For the lower bound, every strict generization in the local spectrum
lies in the punctured spectrum, with unchanged codimension. This
recovers the dimension after adjoining the closed point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable (R : Type u) [CommRing R] [IsLocalRing R]

theorem ringKrullDim_le_of_punctured {n : ℕ}
    (hd : topologicalKrullDim (puncturedSpectrum R) ≤ n) :
    ringKrullDim R ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
  let X := Spec (.of R)
  let U := puncturedSpectrumOpen R
  have hb : krullDim U.toScheme ≤ n := by
    rw [topologicalKrullDim, krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := puncturedSpectrum R))] at hd
    exact hd
  have e : topologicalKrullDim X = ringKrullDim R :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R
  rw [← e, topologicalKrullDim, krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  have hx : coheight x ≤ ((n + 1 : ℕ) : ℕ∞) := by
    refine coheight_le_coe_iff.mpr fun y h => ?_
    have hy : y ∈ U := by
      apply (mem_puncturedSpectrumOpen_iff R _).mpr
      intro he
      apply h.not_ge
      rw [he]
      exact IsLocalRing.specializes_closedPoint x
    let z : U.toScheme := ⟨y, hy⟩
    have hz : coheight z ≤ (n : ℕ∞) := by
      exact_mod_cast (coheight_le_krullDim z).trans hb
    rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top n)]
    change coheight (U.ι z) ≤ _
    rw [coheight_eq_of_etale U.ι z]
    exact hz
  exact_mod_cast hx

theorem height_generic_punctured [IsIntegral (puncturedSpectrum R)] (hd : ringKrullDim R = 2) :
    height (genericPoint (puncturedSpectrum R)) = 1 := by
  have h : topologicalKrullDim (puncturedSpectrum R) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_punctured R (by rw [hd]; exact le_rfl)
  rw [topologicalKrullDim_eq_height_generic] at h
  refine le_antisymm (by exact_mod_cast h) (le_of_not_gt fun hlt => ?_)
  have hzero : topologicalKrullDim (puncturedSpectrum R) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_height_generic]
    rw [← zero_add (1 : ℕ∞), ENat.lt_add_one_iff (show (0 : ℕ∞) ≠ ⊤ from ENat.zero_ne_top)] at hlt
    exact_mod_cast hlt
  have he := ringKrullDim_le_of_punctured R hzero
  rw [hd] at he
  norm_num at he

end AlgebraicGeometry.Scheme.Nisnevich
