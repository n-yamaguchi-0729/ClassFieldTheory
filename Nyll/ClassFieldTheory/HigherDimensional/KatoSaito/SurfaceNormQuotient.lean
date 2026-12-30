/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNormPreimage

/-! # Comparing the finite quotients obtained from connected covers -/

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

local notation "M" => Wiesend.Mixed.normSubgroup p W
local notation "W₀" => Wiesend.Mixed.Classes p
local notation "Q" => C ⧸ (N)

include hA ι in
/-- Completing the local fields and passing to cohomology give the same
finite quotient by a norm group. -/
def wiesendNormEquiv : (W₀ ⧸ M) ≃ₜ+ Q := by
  let f := (QuotientAddGroup.mk' (N)).comp (φ)
  have hs : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective _).comp (wiesend_quotient q p hd hU).surjective
  have hk : M = f.ker := by
    ext a
    rw [← wiesend_mem_normSubgroup_iff q p hd hU hA ι W,
      AddMonoidHom.mem_ker]
    exact (QuotientAddGroup.eq_zero_iff («N» := (N)) (wiesend q p hd hU a)).symm
  let E := QuotientAddGroup.liftEquiv (M) («φ» := f) hs hk
  have := QuotientAddGroup.discreteTopology (Wiesend.Mixed.isOpen_normSubgroup p W)
  have := QuotientAddGroup.discreteTopology (isOpen_normSubgroup q p hd hU W)
  exact ⟨E, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

theorem wiesendNormEquiv_mk (a : W₀) :
    wiesendNormEquiv q p hd hU hA ι W (QuotientAddGroup.mk' (M) a) =
      QuotientAddGroup.mk' (N) (wiesend q p hd hU a) := rfl

/-- The comparison on the norm quotients of henselian idèles. -/
def henselianQuotientEquiv :
    (HenselianClasses p ⧸ henselianNormSubgroup p W) ≃ₜ+ Q :=
  (henselianNormEquiv p W).trans (wiesendNormEquiv q p hd hU hA ι W)

theorem henselianQuotientEquiv_mk (a : HenselianClasses p) :
    henselianQuotientEquiv q p hd hU hA ι W
        (QuotientAddGroup.mk' (henselianNormSubgroup p W) a) =
      QuotientAddGroup.mk' (N) (henselian q p hd hU a) := rfl

theorem normSubgroup_quotient :
    ∃ E : (Q) ≃+ Additive (TopologicalAbelianization π₁ᵉᵗ(z) ⧸ D), ∀ a,
      E (QuotientAddGroup.mk' (N) a) =
        Additive.ofMul (QuotientGroup.mk' (D) ((R) a).toMul) := by
  obtain ⟨E, hE⟩ := Wiesend.Mixed.normSubgroup_quotient p hU z W y
  let A := wiesendNormEquiv q p hd hU hA ι W
  refine ⟨A.symm.toAddEquiv.trans E, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := (wiesend_quotient q p hd hU).surjective a
  rw [reciprocity_wiesend]
  change E (A.symm (A (QuotientAddGroup.mk' (M) b))) = _
  rw [ContinuousAddEquiv.symm_apply_apply, hE]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
