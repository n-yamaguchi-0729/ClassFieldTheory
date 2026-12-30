/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFlag
public import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure
public import StacksFrontier.RingTheory.Henselian.Quotient
public import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
public import StacksFrontier.RingTheory.Nagata.Japanese.N1Criterion

/-! # The normalization of a branch on a henselian local surface

The quotient by a prime divisor is one-dimensional. On a Nagata
surface its normalization is finite, and henselianity makes it local.
In particular this produces an actual discrete valuation ring in the
same function field, including for a singular prime divisor. -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (p : HeightOnePrime R)

/-- The local curve of a prime divisor on the surface. -/
abbrev BranchRing := R ⧸ p.val.asIdeal

/-- Its normalization in the residue field of the corresponding localization. -/
abbrev Normalization := ↥(integralClosure (BranchRing p) (Kappa p))

theorem normalization_fraction : IsFractionRing (Normalization p) (Kappa p) :=
  integralClosure.isFractionRing_of_finite_extension (Kappa p) (Kappa p)

theorem normalization_closed : IsIntegrallyClosed (Normalization p) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (Kappa p)

theorem normalization_dimension :
    ringKrullDim (Normalization p) = ringKrullDim (BranchRing p) := by
  let : FaithfulSMul (BranchRing p) (Normalization p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b h => by
      apply IsFractionRing.injective (BranchRing p) (Kappa p)
      rw [IsScalarTower.algebraMap_apply (BranchRing p) (Normalization p) (Kappa p) a,
        IsScalarTower.algebraMap_apply (BranchRing p) (Normalization p) (Kappa p) b, h]
  exact (Algebra.IsIntegral.ringKrullDim_eq (BranchRing p) (Normalization p)).symm

theorem normalization_finite [IsNagataRing R] :
    Module.Finite (BranchRing p) (Normalization p) :=
  module_finite_integralClosure_of_isN1 _ _
    ((IsNagataRing.isJapaneseRing_quotient p.val.asIdeal).finite (FractionRing (BranchRing p)))

theorem branch_henselian [HenselianLocalRing R] : HenselianLocalRing (BranchRing p) :=
  Stacks.Henselian.henselianLocalRing_quotient p.val.isPrime.ne_top

theorem normalization_local [HenselianLocalRing R] : IsLocalRing (Normalization p) := by
  let := branch_henselian p
  exact Stacks.DiscreteValuationRing.Ramification.isLocalRing_of_isIntegral_of_henselianLocalRing
    (BranchRing p) (Normalization p)

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)

include hdim in
theorem branch_dimension : ringKrullDim (BranchRing p) = 1 := by
  have h : ringKrullDim (BranchRing p) ≤ 1 := by
    simpa only [Nat.cast_one] using Ring.krullDimLE_iff.mp
      (krullDimLE_quotient_of_height_eq_one hdim p.val.asIdeal p.property)
  obtain ⟨x, hx, rfl⟩ := exists_primeDivisor p
  apply ENat.WithBot.add_one_cancel.mp
  exact le_antisymm (add_le_add_left h 1) ((one_add_one_eq_two.le.trans hdim.ge).trans
    (ringKrullDim_le_quotient_span_singleton_succ (R := R) (x := x) hx.not_isUnit))

include hdim in
theorem normalization_dvr [HenselianLocalRing R] [IsNagataRing R] :
    IsDiscreteValuationRing (Normalization p) := by
  let := normalization_finite p
  let : IsNoetherianRing (Normalization p) :=
    IsNoetherianRing.of_finite (BranchRing p) (Normalization p)
  have hd : ringKrullDim (Normalization p) = 1 :=
    (normalization_dimension p).trans (branch_dimension p hdim)
  have h := ((isDiscreteValuationRing_tfae (Normalization p)).out 5 1).mp
    (And.intro (inferInstance : IsNoetherianRing (Normalization p))
      (And.intro (normalization_local p) (And.intro (inferInstance : IsDomain (Normalization p))
        (And.intro (normalization_closed p) hd))))
  exact h.choose_spec

end AlgebraicGeometry.RingMilnor.Surface
