/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceField
public import Mathlib.Algebra.DirectSum.Basic

/-! # The punctured spectrum and the last two Gersten differentials

Identify each closed-point summand of the punctured spectrum with the
function field of the corresponding prime divisor. This identification
carries the actual Milnor stalk residues to the finite family of tame
residues on the local ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry.Scheme TopologicalSpace IsLocalRing Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
open scoped DirectSum

namespace AlgebraicGeometry.RingMilnor.Surface

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

/-- The degree-one Milnor summands at the closed points of the punctured spectrum. -/
abbrev PuncturedDivisors (R : Type u) [CommRing R] [IsLocalRing R] :=
  ⨁ x : closedPoints (puncturedSpectrum R), K ((puncturedSpectrum R).residueField x.val) 1

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (x : closedPoints (puncturedSpectrum R))

local notation "Y" => puncturedSpectrum R
local notation "P" => puncturedPointEquiv hdim x

/-- The degree-one group of the residue field as rational functions on a prime divisor. -/
def puncturedBranchEquiv :
    K ((Y).residueField x.val) 1 ≃+ Additive (Kappa P)ˣ :=
  (symbolsEquiv (ResidueField.mapEquiv (puncturedStalkEquiv hdim x)) 1).trans (unitsEquiv _)

/-- From the geometric direct sum to the algebraic direct sum. -/
def puncturedDivisorEquiv : PuncturedDivisors R ≃+ Residues R :=
  (DirectSum.equivCongrLeft (β := fun z : closedPoints (Y) => K ((Y).residueField z.val) 1)
    (puncturedPointEquiv hdim)).trans
      (DFinsupp.mapRange.addEquiv fun p =>
        puncturedBranchEquiv hdim ((puncturedPointEquiv hdim).symm p))

@[simp]
theorem puncturedDivisorEquiv_apply (b : PuncturedDivisors R) :
    puncturedDivisorEquiv hdim b P = puncturedBranchEquiv hdim x (b x) := rfl

variable [IsIntegral (puncturedSpectrum R)]

include hdim in
theorem puncturedStalk_dvr :
    IsDiscreteValuationRing ((Y).presheaf.stalk x.val) := by
  let : IsDiscreteValuationRing (At P) := dvr _
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (puncturedStalkEquiv hdim x).symm

theorem puncturedBranchEquiv_stalkResidue (a : K (Y).functionField 2) :
    let : IsDiscreteValuationRing ((Y).presheaf.stalk x.val) := puncturedStalk_dvr hdim x
    puncturedBranchEquiv hdim x (stalkResidue x.val 1 a) =
      residueAt P (puncturedFunctionEquiv R a) := by
  intro hv
  let : IsDiscreteValuationRing (At P) := dvr _
  let e := puncturedStalkEquiv hdim x
  let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have h := tameResidue_naturality_of_unramified e.toRingHom
    (puncturedFieldEquiv R).toRingHom (puncturedFieldEquiv_stalk hdim x)
    (map_maximalIdeal_of_surjective e.toRingHom e.surjective) 1
  exact congrArg toUnits (DFunLike.congr_fun h a).symm

/-- Agreement with the geometric differential, specified by all its closed-point values. -/
theorem puncturedDivisorEquiv_residues (a : K (Y).functionField 2) (b : PuncturedDivisors R)
    (h : ∀ z : closedPoints (Y),
      let : IsDiscreteValuationRing ((Y).presheaf.stalk z.val) := puncturedStalk_dvr hdim z
      b z = stalkResidue z.val 1 a) :
    puncturedDivisorEquiv hdim b = residues R (puncturedFunctionEquiv R a) := by
  apply DFinsupp.ext
  intro p
  obtain ⟨z, rfl⟩ := (puncturedPointEquiv hdim).surjective p
  rw [puncturedDivisorEquiv_apply, h z, residues_apply]
  exact puncturedBranchEquiv_stalkResidue hdim z a

end AlgebraicGeometry.RingMilnor.Surface
