/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupRegular
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferLine

/-! # The local surfaces indexed by points of the exceptional projective line -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

open MonicIrreducibleOfDegree

/-- The closed points in the affine coordinate on the exceptional line. -/
abbrev Affines (k : Type u) [Field k] := Σ d, MonicIrreducibleOfDegree k d

/-- Points of the exceptional line, with `none` standing for infinity. -/
abbrev Index (k : Type u) [Field k] := Option (Affines k)

variable {k : Type u} [Field k]

/-- The ideal in the affine coordinate of the chart containing the point. -/
def pointIdeal : Index k → Ideal (Polynomial k)
  | some q => Ideal.span {poly q.2}
  | none => Ideal.span {X}

instance pointIdeal_maximal (i : Index k) : (pointIdeal i).IsMaximal := by
  cases i with
  | some q => exact isMaximal_span_singleton_poly q.2
  | none => exact isMaximal_span_singleton_X

instance pointIdeal_dvr (i : Index k) :
    IsDiscreteValuationRing (Localization.AtPrime (pointIdeal i)) :=
  isDiscreteValuationRing_localizationAtPrime_polynomial _

theorem pointIdeal_some_injective :
    Function.Injective (fun q : Affines k => pointIdeal (some q)) := by
  intro q p h
  apply BassTate.sigma_poly_injective
  exact Polynomial.eq_of_monic_of_associated (monic q.2) (monic p.2)
    (Ideal.span_singleton_eq_span_singleton.mp h)

variable [IsLocalRing R] (a : ParameterFlag R) (hd : ringKrullDim R = 2)

local notation "κ" => ResidueField R

/-- The chosen pair of parameters is reversed for the point at infinity. -/
def flag : Index κ → ParameterFlag R
  | some _ => a
  | none => reverse a hd

/-- The local surface over a closed point of the exceptional line. -/
abbrev Site (i : Index κ) := Spot (flag a hd i) (pointIdeal i)

variable [UniqueFactorizationMonoid R]

attribute [local instance] chart_domain

theorem site_dimension (i : Index (ResidueField R)) : ringKrullDim (Site a hd i) = 2 :=
  spot_dimension (flag a hd i) (pointIdeal i)

/-- The exceptional curve viewed as a height-one prime on the new local surface. -/
abbrev line (i : Index (ResidueField R)) : HeightOnePrime (Site a hd i) :=
  linePrime (flag a hd i) (pointIdeal i)

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
