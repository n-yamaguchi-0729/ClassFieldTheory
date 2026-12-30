/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusIndex
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCycles
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleExtension
public import Nyll.ProCGroups.Abelian.OpenDenseComparison

/-! # Detecting a global conductor by the actual norm on curves -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Passing to zero cycles loses no information on the image of a ray subgroup. -/
theorem modulusRelations_le_iff (I : Modulus U) (H : OpenAddSubgroup (Classes p)) :
    modulusRelations q p I ≤ H.toAddSubgroup.comap (cycles p) ↔
      modulusConditions q p I ≤ restrictToCurves p H := by
  let L := modulusConditions q p I
  let M : OpenAddSubgroup (Classes p) := ⟨curveSubgroup p L, isOpen_curveSubgroup p L⟩
  rw [modulusRelations, curveRelations_eq, ← curveSubgroup_le_iff]
  exact comap_le_iff_of_dense (cycles p) continuous_of_discreteTopology (cycles_dense p) M H

variable [IsIntegral U.toScheme]

/-- The kernel test for a connected cover is exactly the collection of
local inclusions in the inverse images of its norm subgroup. -/
theorem modulusFamily_norm_iff (W : FiniteEtale U.toScheme) [ConnectedSpace W.left]
    (I : Modulus U) :
    ((modulusFamily q p).map (OrderDual.toDual I)).ker ≤
      (normSubgroup p W).comap (cycles p) ↔
    ∀ (C : ClosedCurve p) (a : C.model.Group), a ∈ modulusConditions q p I C →
      fromCurve p C a ∈ normSubgroup p W := by
  rw [modulusFamily_ker]
  exact modulusRelations_le_iff q p I ⟨_, isOpen_normSubgroup p W⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable [IsDominant p] (hU : IsRegular U.toScheme)

include hU in
theorem finite_modulusQuotient (I : Modulus U) :
    Finite (ZeroCycle U.toScheme ⧸ modulusRelations q p I) := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  exact (arithmeticSequence_of_dominant p hU t).finite_curveQuotient (modulusConditions q p I)

include hU in
theorem surjective_modulusFamily_fromGalois :
    Function.Surjective ((modulusFamily q p).fromGalois
      (arithmeticSequence_of_dominant p hU z)) :=
  (modulusFamily q p).surjective_fromGalois _ (modulusFamily_surjective q p)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
