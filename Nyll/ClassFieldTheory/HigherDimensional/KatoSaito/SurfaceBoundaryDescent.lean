/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceBoundaryTransfer
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalFiniteChart

/-! # The reverse inclusion for the surface congruence subgroups -/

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

open Puncture

variable [IsIntegral U.toScheme] [IsDominant p] (hA : HasCommonAffine X)

include hA hU in
theorem surface_boundaryDescent : BoundaryDescent q p hd I hI := by
  have hi : genericPoint X ∉ I.val.support := by
    let x := genericPoint U.toScheme
    exact (isModulus_iff U _).mp I.property _
      ((genericPoint_specializes x.val).mem_open U.isOpen x.property)
  intro x
  apply hasChartExtensions_of_normal_finite q ((H) x.val) I.val hi _ x.val.property
  intro Y _ _ _ _ f _ _ w hw _ het hres
  let qY := f ≫ q
  let pY := (f ⁻¹ᵁ U).ι ≫ qY
  have hdY := dimension_of_finite hd f
  let t : Boundary (pullModulus f I).val := ⟨w, by
    rw [pullModulus_val, Scheme.IdealSheafData.support_comap]
    exact (show f w.val ∈ I.val.support from hw.symm ▸ x.property)⟩
  refine ⟨finiteEvaluation q p I hI f qY pY hdY t,
    finiteEvaluation_relations q p hU I hI f qY pY hdY hA t, ?_⟩
  intro r hr a
  exact finiteEvaluation_pull q p hd I hI f qY pY hdY t x hw het hres r hr a

include hA hI in
/-- A relative cohomology relation already vanishes in the cycle quotient
for the *same* modulus, provided its support is the whole boundary. -/
theorem interiorCycle_ker_le_modulusRelations :
    (interiorCycle e I).ker ≤ modulusRelations q p I := by
  have hi : genericPoint X ∉ I.val.support := by
    let x := genericPoint U.toScheme
    exact (isModulus_iff U _).mp I.property _
      ((genericPoint_specializes x.val).mem_open U.isOpen x.property)
  exact interiorCycle_ker_le_of_descent q p hd hU I hI hi
    (surface_boundaryDescent q p hd hU I hI hA)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
