/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFundamental

/-! # Wiesend classes and henselian idèles on an arithmetic surface -/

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

open AlgebraicGeometry.FiniteEtale
open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

local notation "g" => interiorCycle e
local notation "ht" => transition_interiorCycle e
local notation "hr" => respectsCurveRelations_interiorCycle q p hd hU

open Topology ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable [IsIntegral U.toScheme] [IsDominant p]
    (hA : MilnorSupport.HasCommonAffine X)
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p
local notation "T" => curveCohomologySystem q p

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "seq" => arithmeticSequence_of_dominant p hU z
local notation "R" => reciprocity q p hd hU hA ι z
local notation "W" => Wiesend.Mixed.Classes p
local notation "C" => AddSubgroup.connectedComponentOfZero (W)
local notation "π" => Wiesend.Mixed.reciprocity p z

theorem reciprocity_symm_reciprocity (a : W) :
    (R).symm ((π) a) = wiesend q p hd hU a :=
  galois_reciprocity q p hd hU z a

theorem reciprocity_wiesend (a : W) :
    (R) (wiesend q p hd hU a) = (π) a := by
  rw [← reciprocity_symm_reciprocity q p hd hU hA ι z, ContinuousAddEquiv.apply_symm_apply]

theorem reciprocity_symm_henselianReciprocity (a : HenselianClasses p) :
    (R).symm (henselianReciprocity p z a) = henselian q p hd hU a :=
  galois_henselianReciprocity q p hd hU z a

theorem reciprocity_henselian (a : HenselianClasses p) :
    (R) (henselian q p hd hU a) = henselianReciprocity p z a := by
  rw [← reciprocity_symm_henselianReciprocity q p hd hU hA ι z,
    ContinuousAddEquiv.apply_symm_apply]

/-- Identification of the group of connected components of the Wiesend
group with the Kato–Saito class group. -/
def componentEquiv : (W ⧸ C) ≃ₜ+ classGroup U 2 :=
  (seq).componentEquiv.trans (R).symm

local notation "Φ" => componentEquiv q p hd hU hA ι z

theorem componentEquiv_mk (a : W) :
    (Φ) (QuotientAddGroup.mk a) = wiesend q p hd hU a :=
  reciprocity_symm_reciprocity q p hd hU hA ι z a

theorem componentEquiv_symm_wiesend (a : W) :
    (Φ).symm (wiesend q p hd hU a) = QuotientAddGroup.mk a :=
  (Φ).symm_apply_eq.mpr (componentEquiv_mk q p hd hU hA ι z a).symm

theorem componentEquiv_symm_cycle (a : ZeroCycle U.toScheme) :
    (Φ).symm (cycle q hd hU a) = QuotientAddGroup.mk (cycles p a) := by
  rw [← wiesend_cycles q p hd hU, componentEquiv_symm_wiesend]

include hA ι in
theorem wiesend_ker : (wiesend q p hd hU).toAddMonoidHom.ker = C := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  rw [← (arithmeticSequence_of_dominant p hU t).kernel]
  ext a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  change wiesend q p hd hU a = 0 ↔ Wiesend.Mixed.reciprocity p t a = 0
  rw [← reciprocity_wiesend q p hd hU hA ι t]
  exact (map_eq_zero_iff _ (reciprocity q p hd hU hA ι t).injective).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
