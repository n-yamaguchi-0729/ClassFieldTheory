/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCompletion

/-! # Reciprocity via a common ideal on the compactification

Under the totally imaginary hypothesis, the inverse limit of cycle
quotients by ray relations imposed by a single ideal computes the whole
abelianized fundamental group. The comparison is characterized on cycles
and on the two Wiesend groups.
-/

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

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable [IsIntegral U.toScheme] [IsDominant p]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField) (hU : IsRegular U.toScheme)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "Q" => modulusFamily q p
local notation "S" => modulusSystem q p
local notation "seq" => arithmeticSequence_of_dominant p hU z
local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

include e hU in
theorem modulusFamily_cofinal : (modulusFamily q p).Cofinal := by
  have := isNormal_of_isRegular _ hU
  exact ((Q).cofinal_iff_hasConductors hU).mpr (modulusFamily_hasConductors q p e)

/-- The reciprocity isomorphism for the common-modulus cycle groups. -/
def modulusReciprocity : (S).inverseLimit ≃ₜ+ B :=
  (Q).reciprocityEquiv seq (modulusFamily_surjective q p) (modulusFamily_cofinal q p e hU)

theorem modulusReciprocity_symm_artin (a : ZeroCycle U.toScheme) :
    (modulusReciprocity q p e hU z).symm (artin p z a) = (Q).classOf a :=
  (Q).fromGalois_artin seq a

theorem modulusReciprocity_symm_reciprocity (a : Classes p) :
    (modulusReciprocity q p e hU z).symm (reciprocity p z a) = (Q).fromWiesend a :=
  (Q).fromGalois_reciprocity seq a

theorem modulusReciprocity_symm_henselianReciprocity (a : HenselianClasses p) :
    (modulusReciprocity q p e hU z).symm (henselianReciprocity p z a) =
      (Q).fromHenselian a :=
  (Q).fromGalois_henselianReciprocity seq a

theorem modulusReciprocity_classOf (a : ZeroCycle U.toScheme) :
    modulusReciprocity q p e hU z ((Q).classOf a) = artin p z a :=
  by rw [← modulusReciprocity_symm_artin q p e hU z, ContinuousAddEquiv.apply_symm_apply]

/-- Comparison directly with the Wiesend group modulo its identity component. -/
def componentModulusEquiv :
    (Classes p ⧸ AddSubgroup.connectedComponentOfZero (Classes p)) ≃ₜ+ (S).inverseLimit :=
  (seq).componentEquiv.trans (modulusReciprocity q p e hU z).symm

theorem componentModulusEquiv_mk (a : Classes p) :
    componentModulusEquiv q p e hU z (QuotientAddGroup.mk a) = (Q).fromWiesend a := by
  change (modulusReciprocity q p e hU z).symm ((seq).componentEquiv _) = _
  rw [ArithmeticSequence.componentEquiv_mk, modulusReciprocity_symm_reciprocity]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
