/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNormQuotient

/-! # Pointed abelian covers of an open arithmetic surface -/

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

open scoped FintypeCatDiscrete
local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "ρ" => AddEquiv.toAddMonoidHom (ContinuousAddEquiv.toAddEquiv (R))

variable (H : AddSubgroup (classGroup U 2))

theorem corresponds (ho : IsOpen (H : Set C)) : Corresponds ρ H := by
  have : CompactSpace B := inferInstanceAs (CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  apply corresponds_of_dense _ _ (R).surjective.denseRange
  let D' : OpenAddSubgroup B :=
    ⟨H.comap (R).symm.toAddMonoidHom, ho.preimage (R).symm.continuous⟩
  refine ⟨D', ?_⟩
  ext a
  change (R).symm ((R) a) ∈ H ↔ a ∈ H
  rw [ContinuousAddEquiv.symm_apply_apply]

theorem exists_abelian_cover (ho : IsOpen (H : Set C)) :
    ∃ (V : FiniteEtale U.toScheme) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      normSubgroup q p hd hU V = H ∧ RealizesQuotient z ρ H V := by
  obtain ⟨V, hV, ha, hr, he⟩ := exists_pointed_deck_quotient z ρ H (R).continuous
    (R).surjective.denseRange (corresponds q p hd hU hA ι z H ho)
  have := connectedSpace_left_of_isConnected V
  let v := V.left.algClosedPointHom (Classical.arbitrary V.left)
  exact ⟨V, hV, ha, AddSubgroup.ext fun a =>
    (mem_normSubgroup_iff q p hd hU hA ι z V v a).trans (hr v a).symm, he⟩

/-- A connected finite étale cover has the same norm group as its maximal
abelian subcover. The pointed deck quotient is the cohomological quotient. -/
theorem exists_maximal_abelian_norm_subcover :
    ∃ (V : FiniteEtale U.toScheme) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      Nonempty (W ⟶ V) ∧ normSubgroup q p hd hU V = (N) ∧
      (∀ (T : FiniteEtale U.toScheme) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
      RealizesQuotient z ρ (N) V := by
  obtain ⟨V, hV, ha, hv, he⟩ := exists_abelian_cover q p hd hU hA ι z _
    (isOpen_normSubgroup q p hd hU W)
  refine ⟨V, hV, ha, (hom_iff_normSubgroup_le q p hd hU hA ι W V).mpr hv.ge, hv, ?_, he⟩
  intro T _ _
  have := connectedSpace_left_of_isConnected V
  rw [hom_iff_normSubgroup_le q p hd hU hA ι W T,
    hom_iff_normSubgroup_le q p hd hU hA ι V T, hv]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
