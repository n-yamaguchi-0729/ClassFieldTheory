/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersSum
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePostcompose
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceChart
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCriterion

/-! # Finite-valued branch characters on normal covers of arithmetic surfaces -/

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
    (hU : IsRegular U.toScheme)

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

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsNormal X] [AlgebraicGeometry.IsNormal Y]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y] in
include f hd in
theorem dimension_of_finite : topologicalKrullDim Y = 2 := by
  have : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective f).trans hd

variable [IsIntegral U.toScheme] [IsDominant p]

/-- Evaluate at a single point of a finite cover, retaining values in the
modulus quotient of the original surface. -/
def finiteEvaluation (w : Boundary (L).val) :
    BranchTerms ((L).val.stalkIdeal w.val.val) →+ (M).X (OrderDual.toDual I) :=
  (P).comp (branchEvaluation ((L).val.stalkIdeal w.val.val) ((χ) w))

omit [AlgebraicGeometry.IsNormal X] in
include hU in
/-- Finiteness on the base suffices, even if the new open has singular points. -/
theorem finiteEvaluation_relations (hA : HasCommonAffine X) (w : Boundary (L).val) :
    branchRelations ((L).val.stalkIdeal w.val.val) ≤
      (finiteEvaluation q p I hI f qY pY hdY w).ker := by
  have : Finite ((M).X (OrderDual.toDual I)) := finite_modulusQuotient q p hU I
  have hi : genericPoint Y ∉ (L).val.support := by
    rw [pullModulus_val, Scheme.IdealSheafData.support_comap]
    change f (genericPoint Y) ∉ I.val.support
    rw [genericPoint_eq_of_isDominant]
    let x := genericPoint U.toScheme
    exact (isModulus_iff U _).mp I.property _
      ((genericPoint_specializes x.val).mem_open U.isOpen x.property)
  exact branchRelations_le_ker_postcompose (L).val (χ) (P)
    (hasSurfaceModulus_surfaceCharacters qY pY hdY (L) (pullModulus_support f I hI))
    (hA.of_affineHom f) (fun x => coheight_closedPoint qY hdY x.val)
    (surfaceCharacter_finite qY pY hdY (L) (pullModulus_support f I hI))
    (finsum_surfaceCharacter qY pY hdY (L) (pullModulus_support f I hI)) hi hdY.le w

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
