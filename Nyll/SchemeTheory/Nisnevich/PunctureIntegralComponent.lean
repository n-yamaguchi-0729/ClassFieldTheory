/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.SymbolComparison

/-! # Comparing branch units with functions on integral curves

The algebraic order on a height-one prime of a local surface ring
is the geometric order of the corresponding rational function on
the reduced closure of the point. The field comparison uses the
specialization maps and is independent of the choice of a closed point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

open Stacks.Chow RingMilnor RingMilnor.Surface IsLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (x : X)

/-- Milnor classes of degree one as rational functions on the reduced point closure. -/
def curveFunction :
    K (X.residueField x) 1 ≃+ Additive (integralComponentAt x).subscheme.functionFieldˣ :=
  (unitsEquiv _).trans
    (Units.mapEquiv (functionFieldIntegralComponentEquiv x).symm.toMulEquiv).toAdditive

variable (p : HeightOnePrime (X.presheaf.stalk x))

local notation "q" => pointOfHeightOnePrime p

theorem stalkPrimeEquiv_symm :
    (stalkPrimeEquiv x p).symm = localizationEquivStalkOfHeightOnePrime p := by
  apply RingEquiv.toRingHom_injective
  apply IsLocalization.ringHom_ext p.val.asIdeal.primeCompl
  apply RingHom.ext
  intro r
  change (stalkPrimeEquiv x p).symm (algebraMap (X.presheaf.stalk x) (At p) r) =
    localizationEquivStalkOfHeightOnePrime p (algebraMap (X.presheaf.stalk x) (At p) r)
  rw [localizationEquivStalkOfHeightOnePrime_algebraMap]
  exact (stalkPrimeEquiv x p).symm_apply_eq.mpr (stalkPrimeEquiv_specializes x p r).symm

theorem stalkBranchEquiv_back (b : K (X.residueField (q)) 1) :
    ResidueField.mapEquiv (localizationEquivStalkOfHeightOnePrime p)
      ((stalkBranchEquiv x p b).toMul : Kappa p) =
        ((unitsEquiv (X.residueField (q)) b).toMul : X.residueField (q)) := by
  let e := ResidueField.mapEquiv (stalkPrimeEquiv x p)
  have he : stalkBranchEquiv x p b =
      (Units.map e.toRingHom.toMonoidHom).toAdditive (unitsEquiv (X.residueField (q)) b) :=
    DFunLike.congr_fun (map_toUnits e.toRingHom) b
  rw [← stalkPrimeEquiv_symm x p, he]
  exact e.symm_apply_apply _

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem branchOrder_stalkBranchEquiv (hdim : ringKrullDim (X.presheaf.stalk x) = 2)
    (b : K (X.residueField (q)) 1) :
    branchOrder hdim p (stalkBranchEquiv x p b) =
      (integralComponentAt (q)).subscheme.ord (curveFunction (q) b).toMul
        (closurePointOfHeightOnePrime p) := by
  refine (heightOneOrd_eq_ord_integralComponentAt hdim p (stalkBranchEquiv x p b).toMul).trans ?_
  rw [stalkBranchEquiv_back]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
