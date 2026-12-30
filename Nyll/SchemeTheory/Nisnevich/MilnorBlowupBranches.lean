/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupCenter
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupAlong

/-! # Normalized valuations of a curve through a surface point -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

open Stacks.Normalization

variable (p : HeightOnePrime R)

/-- The points of the normalization of a local curve. -/
abbrev Vals := MaximalSpectrum (Normalization p)

variable (v : Vals p)

/-- The corresponding valuation ring in the function field of the curve. -/
abbrev ValRing := Localization.AtPrime v.asIdeal

/-- The specialization from the surface to this valuation ring. -/
def toVal : R →+* ValRing p v :=
  (algebraMap (BranchRing p) (ValRing p v)).comp (Ideal.Quotient.mk p.val.asIdeal)

omit [IsDomain R] [IsNoetherianRing R] in
theorem toVal_eq (r : R) :
    toVal p v r = algebraMap (BranchRing p) (ValRing p v) (Ideal.Quotient.mk p.val.asIdeal r) :=
  rfl

/-- The function field of the curve as the fraction field of its valuation ring. -/
abbrev valAlgebra : Algebra (ValRing p v) (Kappa p) :=
  localizationAlgebra (BranchRing p) (Kappa p) v.asIdeal

attribute [local instance] valAlgebra

omit [IsDomain R] [IsNoetherianRing R] in
theorem valFraction : IsFractionRing (ValRing p v) (Kappa p) :=
  isFractionRing_localization (BranchRing p) (Kappa p) v.asIdeal

omit [IsDomain R] [IsNoetherianRing R] in
theorem valTower : IsScalarTower (BranchRing p) (ValRing p v) (Kappa p) :=
  isScalarTower_localization' (BranchRing p) (Kappa p) v.asIdeal

attribute [local instance] valFraction valTower

omit [IsDomain R] [IsNoetherianRing R] in
theorem toVal_base (r : R) :
    algebraMap (ValRing p v) (Kappa p) (toVal p v r) = algebraMap R (Kappa p) r := by
  rw [toVal_eq, ← IsScalarTower.algebraMap_apply]
  rfl

omit [IsDomain R] [IsNoetherianRing R] in
theorem toVal_ker : (toVal p v).ker = p.val.asIdeal := by
  refine Ideal.ext fun x => ?_
  rw [RingHom.mem_ker, ← IsFractionRing.to_map_eq_zero_iff
    (R := ValRing p v) (K := Kappa p), toVal_base, Ideal.algebraMap_residueField_eq_zero]

omit [IsDomain R] [IsNoetherianRing R] in
theorem toVal_clear : Clears (S := ValRing p v) (toVal p v) ⊥ := by
  intro b
  obtain ⟨x, y, hy, e⟩ := clears_of_fraction
    (R := BranchRing p) (F := Kappa p) (B := ValRing p v) b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, y, hy, e⟩

variable [IsLocalRing R]

omit [IsDomain R] [IsNoetherianRing R] in
theorem toVal_local : IsLocalHom (toVal p v) := by
  let : IsLocalRing (BranchRing p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk p.val.asIdeal) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have := isLocalHom_algebraMap_localization (BranchRing p) (Kappa p) v.asIdeal
  unfold toVal
  infer_instance

variable (hd : ringKrullDim R = 2)

include hd in
omit [IsDomain R] in
theorem valDvr : IsDiscreteValuationRing (ValRing p v) := by
  let : IsLocalRing (BranchRing p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  exact (normalizationDvrFamily (BranchRing p) (Kappa p)
    (curveDimension hd p)).isDiscreteValuationRing v

variable {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (f : R →+* V) [IsLocalHom f]

include hd in
omit [IsDomain R] in
/-- A birational discrete valuation of an incident curve singles out a unique branch. -/
theorem exists_unique_branch (hk : p.val.asIdeal = f.ker) (hc : Clears f ⊥) :
    ∃! v : Vals p, ∃ e : ValRing p v ≃+* V, ∀ r, e (toVal p v r) = f r := by
  let : IsLocalRing (BranchRing p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let π := Ideal.Quotient.mk p.val.asIdeal
  let g : BranchRing p →+* V :=
    Ideal.Quotient.lift _ f (fun a h => (SetLike.ext_iff.mp hk a).mp h)
  have hi : Function.Injective g := RingHom.lift_injective_of_ker_le_ideal _ _ hk.ge
  have : IsLocalHom g := by
    refine IsLocalHom.mk fun a ha => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (isUnit_of_map_unit f r ha).map π
  have hg : Clears g ⊥ := clears_extension (f := π) hc (fun _ => rfl)
  obtain ⟨w, ⟨e, he⟩, hw⟩ := exists_unique_center (Kappa p) (curveDimension hd p) g hi hg
  refine ⟨w, ⟨e, fun r => he (π r)⟩, ?_⟩
  rintro m ⟨d, hd⟩
  refine hw m ⟨d, ?_⟩
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact hd r

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
