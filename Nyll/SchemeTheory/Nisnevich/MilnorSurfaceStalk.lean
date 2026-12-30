/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePunctured
public import Nyll.SchemeTheory.Nisnevich.PunctureGeometry
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.OutsideFamily

/-! # Milnor residues through a point and the height-one primes of its local ring

At any point of an integral normal locally noetherian scheme, the
specialization maps identify all its prime-divisor stalks with the
height-one localizations. This carries the geometric residues on the
common function field to the algebraic tame residues on the stalk. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing Stacks.Chow
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X : Scheme.{u}} (x : X) (p : HeightOnePrime (X.presheaf.stalk x))

local notation "R" => X.presheaf.stalk x
local notation "q" => pointOfHeightOnePrime p

/-- The stalk at a prime divisor as a localization of the given local ring. -/
def stalkPrimeEquiv : X.presheaf.stalk (q) ≃+* At p :=
  let : Algebra (R) (X.presheaf.stalk (q)) :=
    (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p)).hom.toAlgebra
  let : IsLocalization p.val.asIdeal.primeCompl (X.presheaf.stalk (q)) :=
    isLocalization_stalk_of_specializes (pointOfHeightOnePrime_specializes p) p.val rfl
  (Localization.algEquiv p.val.asIdeal.primeCompl (X.presheaf.stalk (q))).symm.toRingEquiv

theorem stalkPrimeEquiv_specializes (a : R) :
    stalkPrimeEquiv x p
      (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p) a) =
        algebraMap (R) (At p) a := by
  let : Algebra (R) (X.presheaf.stalk (q)) :=
    (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p)).hom.toAlgebra
  let : IsLocalization p.val.asIdeal.primeCompl (X.presheaf.stalk (q)) :=
    isLocalization_stalk_of_specializes (pointOfHeightOnePrime_specializes p) p.val rfl
  exact (Localization.algEquiv p.val.asIdeal.primeCompl (X.presheaf.stalk (q))).symm.commutes a

/-- The multiplicative group in the residue field on a prime divisor. -/
def stalkBranchEquiv : K (X.residueField (q)) 1 ≃+ Additive (Kappa p)ˣ :=
  (symbolsEquiv (ResidueField.mapEquiv (stalkPrimeEquiv x p)) 1).trans (unitsEquiv _)

/-- Degree-one Milnor terms on all prime divisors through a point. -/
abbrev StalkDivisors := ⨁ z : Branch x, K (X.residueField z.val) 1

/-- The geometric sum of branch terms as the direct sum on the local spectrum. -/
def stalkDivisorEquiv : StalkDivisors x ≃+ Residues (R) :=
  (DirectSum.equivCongrLeft (β := fun z : Branch x => K (X.residueField z.val) 1)
    (heightOnePrimeEquivCoheightOneGenerization x).symm).trans
      (DFinsupp.mapRange.addEquiv fun z => stalkBranchEquiv x z)

@[simp]
theorem stalkDivisorEquiv_apply (b : StalkDivisors x) :
    stalkDivisorEquiv x b p =
      stalkBranchEquiv x p (b (heightOnePrimeEquivCoheightOneGenerization x p)) := rfl

variable [IsIntegral X]

/-- The generic Milnor group as the Milnor group of the fraction field of the stalk. -/
def stalkFunctionEquiv : K X.functionField 2 ≃+ K (FractionRing (R)) 2 :=
  symbolsEquiv (functionFieldEquivFractionRing x).toRingEquiv 2

theorem stalkFieldEquiv_commutes (a : X.presheaf.stalk (q)) :
    functionFieldEquivFractionRing x (algebraMap (X.presheaf.stalk (q)) X.functionField a) =
      algebraMap (At p) (FractionRing (R)) (stalkPrimeEquiv x p a) := by
  let h := pointOfHeightOnePrime_specializes p
  let : Algebra (R) (X.presheaf.stalk (q)) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let : IsLocalization p.val.asIdeal.primeCompl (X.presheaf.stalk (q)) :=
    isLocalization_stalk_of_specializes h p.val rfl
  have he :
      (functionFieldEquivFractionRing x).toRingEquiv.toRingHom.comp
          (algebraMap (X.presheaf.stalk (q)) X.functionField) =
        (algebraMap (At p) (FractionRing (R))).comp (stalkPrimeEquiv x p).toRingHom := by
    apply IsLocalization.ringHom_ext p.val.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change functionFieldEquivFractionRing x (algebraMap (X.presheaf.stalk (q)) X.functionField
      (algebraMap (R) (X.presheaf.stalk (q)) r)) =
        algebraMap (At p) (FractionRing (R)) (stalkPrimeEquiv x p (X.presheaf.stalkSpecializes h r))
    rw [algebraMap_stalk_functionField_algebraMap h, AlgEquiv.commutes,
      stalkPrimeEquiv_specializes, ← IsScalarTower.algebraMap_apply]
  exact RingHom.congr_fun he a

variable [IsLocallyNoetherian X] [IsNormal X]

attribute [local instance] IsNormal.stalk_normal

theorem stalkBranchEquiv_stalkResidue (a : K X.functionField 2) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (q)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x p)
    stalkBranchEquiv x p (stalkResidue (q) 1 a) =
      residueAt p (stalkFunctionEquiv x a) := by
  intro hv
  let : IsDiscreteValuationRing (At p) := dvr _
  let e := stalkPrimeEquiv x p
  let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have h := tameResidue_naturality_of_unramified e.toRingHom
    (functionFieldEquivFractionRing x).toRingEquiv.toRingHom (stalkFieldEquiv_commutes x p)
    (map_maximalIdeal_of_surjective e.toRingHom e.surjective) 1
  exact congrArg RingMilnor.toUnits (DFunLike.congr_fun h a).symm

/-- The geometric residue family maps to the algebraic Gersten differential. -/
theorem stalkDivisorEquiv_residues (a : K X.functionField 2) (b : StalkDivisors x)
    (h : ∀ z : Branch x,
      let : IsDiscreteValuationRing (X.presheaf.stalk z.val) := z.dvr
      b z = stalkResidue z.val 1 a) :
    stalkDivisorEquiv x b = residues (R) (stalkFunctionEquiv x a) := by
  apply DFinsupp.ext
  intro p
  rw [stalkDivisorEquiv_apply, h _, residues_apply]
  exact stalkBranchEquiv_stalkResidue x p a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
