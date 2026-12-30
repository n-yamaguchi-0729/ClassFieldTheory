/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlagSymbols
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk

/-! # Geometric coordinates on the Gersten complex in arbitrary weight -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing Stacks.Chow
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Weighted

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X : Scheme.{u}} (x : X) (p : HeightOnePrime (X.presheaf.stalk x)) (n : ℕ)

local notation "R" => X.presheaf.stalk x
local notation "q" => pointOfHeightOnePrime p

/-- The coordinate change on a single prime divisor. -/
def stalkBranchEquiv : K (X.residueField (q)) (n + 1) ≃+ K (Kappa p) (n + 1) :=
  symbolsEquiv (ResidueField.mapEquiv (stalkPrimeEquiv x p)) (n + 1)

/-- Milnor terms at all codimension-one points through x. -/
abbrev StalkDivisors := ⨁ z : Branch x, K (X.residueField z.val) (n + 1)

/-- The branch sum in geometric and local algebra coordinates. -/
def stalkDivisorEquiv : StalkDivisors x n ≃+ Gersten.Residues (R) n :=
  (DirectSum.equivCongrLeft (β := fun z : Branch x => K (X.residueField z.val) (n + 1))
    (heightOnePrimeEquivCoheightOneGenerization x).symm).trans
      (DFinsupp.mapRange.addEquiv fun z => stalkBranchEquiv x z n)

@[simp]
theorem stalkDivisorEquiv_apply (b : StalkDivisors x n) :
    stalkDivisorEquiv x n b p =
      stalkBranchEquiv x p n (b (heightOnePrimeEquivCoheightOneGenerization x p)) := rfl

theorem stalkDivisorEquiv_of [DecidableEq (Branch x)] (a : K (X.residueField (q)) (n + 1)) :
    stalkDivisorEquiv x n (DirectSum.of (fun z : Branch x => K (X.residueField z.val) (n + 1))
      (heightOnePrimeEquivCoheightOneGenerization x p) a) =
        Gersten.single p n (stalkBranchEquiv x p n a) := by
  apply DFinsupp.ext
  intro r
  rw [stalkDivisorEquiv_apply]
  by_cases h : p = r
  · subst r
    erw [DirectSum.of_eq_same, Gersten.single_apply]
  · erw [DirectSum.of_eq_of_ne _ _ _ ((heightOnePrimeEquivCoheightOneGenerization x).injective.ne
      (Ne.symm h)), map_zero, Gersten.single_apply_ne h]

variable [IsIntegral X]

/-- The generic Milnor group as the Milnor group of the fraction field of the stalk. -/
def stalkFunctionEquiv : K X.functionField (n + 2) ≃+ K (FractionRing (R)) (n + 2) :=
  symbolsEquiv (functionFieldEquivFractionRing x).toRingEquiv (n + 2)

variable [IsLocallyNoetherian X] [IsNormal X]

attribute [local instance] IsNormal.stalk_normal

theorem stalkBranchEquiv_stalkResidue (a : K X.functionField (n + 2)) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (q)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x p)
    stalkBranchEquiv x p n (stalkResidue (q) (n + 1) a) =
      Gersten.residueAt p n (stalkFunctionEquiv x n a) := by
  intro hv
  let : IsDiscreteValuationRing (At p) := dvr _
  let e := stalkPrimeEquiv x p
  let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have h := tameResidue_naturality_of_unramified e.toRingHom
    (functionFieldEquivFractionRing x).toRingEquiv.toRingHom (stalkFieldEquiv_commutes x p)
    (map_maximalIdeal_of_surjective e.toRingHom e.surjective) (n + 1)
  exact (DFunLike.congr_fun h a).symm

theorem stalkDivisorEquiv_residues (a : K X.functionField (n + 2)) (b : StalkDivisors x n)
    (h : ∀ z : Branch x,
      let : IsDiscreteValuationRing (X.presheaf.stalk z.val) := z.dvr
      b z = stalkResidue z.val (n + 1) a) :
    stalkDivisorEquiv x n b = Gersten.residues (R) n (stalkFunctionEquiv x n a) := by
  apply DFinsupp.ext
  intro p
  rw [stalkDivisorEquiv_apply, h _, Gersten.residues_apply]
  exact stalkBranchEquiv_stalkResidue x p n a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Weighted
