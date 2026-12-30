/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCriterion

/-! # Detecting a norm by arithmetic surface reciprocity -/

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

open AlgebraicGeometry.FiniteEtale
open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

open Topology ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable [IsIntegral U.toScheme] [IsDominant p]

open ProCGroups.Abelian CategoryTheory.PreGaloisCategory

local notation "φ" => ContinuousAddMonoidHom.toAddMonoidHom (wiesend q p hd hU)
local notation "C" => classGroup U 2

variable (hA : HasCommonAffine X)
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)
    {Ω Ψ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ψ] [IsSepClosed Ψ]
    (z : Spec (.of Ω) ⟶ U.toScheme)
    (W : FiniteEtale U.toScheme) [ConnectedSpace W.left]
    (y : Spec (.of Ψ) ⟶ W.left)

local notation "N" => normSubgroup q p hd hU W
local notation "R" => reciprocity q p hd hU hA ι z
local notation "G" => abelianFundamentalGroupHom (X := W.left) (Y := U.toScheme) y W.hom z
local notation "D" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (G))

include hA ι in
theorem comap_normSubgroup :
    (N).comap (φ) = Wiesend.Mixed.normSubgroup p W := by
  rw [normSubgroup, AddSubgroup.comap_map_eq, wiesend_ker q p hd hU hA ι,
    sup_eq_left, component_eq_iInf]
  exact iInf_le _
    (⟨_, Wiesend.Mixed.isOpen_normSubgroup p W⟩ : OpenAddSubgroup (Wiesend.Mixed.Classes p))

include hA ι in
theorem wiesend_mem_normSubgroup_iff (a : Wiesend.Mixed.Classes p) :
    wiesend q p hd hU a ∈ N ↔ a ∈ Wiesend.Mixed.normSubgroup p W :=
  SetLike.ext_iff.mp (comap_normSubgroup q p hd hU hA ι W) a

include hA ι in
theorem henselian_mem_normSubgroup_iff (a : HenselianClasses p) :
    henselian q p hd hU a ∈ N ↔ a ∈ henselianNormSubgroup p W := by
  rw [henselian_apply, wiesend_mem_normSubgroup_iff q p hd hU hA ι W, henselianNormSubgroup_eq]
  rfl

theorem mem_normSubgroup_iff (a : C) :
    a ∈ N ↔ ((R) a).toMul ∈ D := by
  obtain ⟨b, rfl⟩ := (wiesend_quotient q p hd hU).surjective a
  rw [reciprocity_wiesend, wiesend_mem_normSubgroup_iff q p hd hU hA ι W]
  exact Wiesend.Mixed.mem_normSubgroup_iff p hU z W y b

include hA ι in
theorem cycle_mem_normSubgroup_iff (a : ZeroCycle U.toScheme) :
    cycle q hd hU a ∈ N ↔ (Wiesend.Mixed.artin p z a).toMul ∈ D := by
  rw [mem_normSubgroup_iff q p hd hU hA ι z W y, reciprocity_cycle]

include hA ι in
theorem normSubgroup_le_iff (V : FiniteEtale U.toScheme) [ConnectedSpace V.left] :
    (N) ≤ normSubgroup q p hd hU V ↔
      Wiesend.Mixed.normSubgroup p W ≤ Wiesend.Mixed.normSubgroup p V := by
  constructor
  · intro h
    simpa only [comap_normSubgroup q p hd hU hA ι] using AddSubgroup.comap_mono (f := φ) h
  exact fun h => AddSubgroup.map_mono h

include hA ι in
theorem hom_iff_normSubgroup_le (V : FiniteEtale U.toScheme) [IsGalois V]
    [IsMulCommutative (Aut V)] :
    Nonempty (W ⟶ V) ↔ (N) ≤ normSubgroup q p hd hU V := by
  have := connectedSpace_left_of_isConnected V
  rw [normSubgroup_le_iff q p hd hU hA ι]
  exact Wiesend.Mixed.hom_iff_normSubgroup_le p hU W V

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
