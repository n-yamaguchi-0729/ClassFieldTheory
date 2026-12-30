/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceBranchSymbol
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceReverseCriterion

/-! # Compatibility of finite evaluations and the local branch norm identity -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme) (hX : IsRegular X)

local notation "e" => pointDegree q hd hU

open RingMilnor RingMilnor.Surface
open scoped DirectSum

attribute [local instance] Scheme.smallNisnevichGrothendieck IsNormal.stalk_normal

variable (I : Modulus U) (hI : I.val.support = U.compl)

local notation "M" => (modulusSystem q p)
local notation "H" => coheight_closedPoint q hd

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)

local notation "L" => pullModulus f I
local notation "χ" => surfaceCharacters qY pY hdY (L) (pullModulus_support f I hI)
local notation "P" => modulusPush q p f qY pY I

open Puncture

local notation "E" => finiteEvaluation q p I hI f qY pY hdY

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNormal X]
    [AlgebraicGeometry.IsNormal Y] [IsDominant f] in
/-- Read the sum over the generizations of a fixed point on a finite cover.
The terms are taken on the normalizations of the corresponding curves. -/
theorem finsum_finiteEvaluation (w : Boundary (L).val) {r : X}
    (hr : r ∉ I.val.support) (a : K (X.residueField r) 1)
    (hw : w.val.val ∉ f ⁻¹ᵁ U) (hu : r ∈ U) :
    (∑ᶠ t : {t : Branch w.val.val // f t.val = r},
      (E) w (Branch.putTerm (I.val.comap f) t.val
        (Branch.notMem_over f I.val hr t.val t.property)
        (Branch.pullResidue f t.val t.property a))) =
    ∑ᶠ t : {t : Branch w.val.val // f t.val = r}, (P)
      (branchSymbol qY pY hdY (L) w.val hw t.val
        (show f t.val.val ∈ U from t.property.symm ▸ hu)
        (Branch.pullResidue f t.val t.property a)) := by
  apply finsum_congr
  intro t
  exact finiteEvaluation_putTerm q p I hI f qY pY hdY w t.val
    (Branch.notMem_over f I.val hr t.val t.property)
    (Branch.pullResidue f t.val t.property a) hw (show f t.val.val ∈ U from t.property.symm ▸ hu)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
