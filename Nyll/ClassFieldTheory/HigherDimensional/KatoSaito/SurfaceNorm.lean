/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceComponent
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormClassification

/-! # Open subgroups and arithmetic norms on a surface -/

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

/-- The classes obtained by norm from a cover of the open. This definition
also works without choosing a compactification of the covering scheme. -/
def normSubgroup (W : FiniteEtale U.toScheme) : AddSubgroup C :=
  (Wiesend.Mixed.normSubgroup p W).map (φ)

variable (W : FiniteEtale U.toScheme) [ConnectedSpace W.left]

local notation "N" => normSubgroup q p hd hU W

theorem isOpen_normSubgroup : IsOpen ((N) : Set C) := by
  apply (wiesend_quotient q p hd hU).isCoinducing.isOpen_preimage.mp
  change IsOpen (((N).comap (φ)) : Set (Wiesend.Mixed.Classes p))
  exact AddSubgroup.isOpen_mono (AddSubgroup.le_comap_map _ _)
    (Wiesend.Mixed.isOpen_normSubgroup p W)

variable (H : AddSubgroup (classGroup U 2))

include q p hd hU in
theorem exists_abelian_norm (ho : IsOpen (H : Set C)) :
    ∃ (T : FiniteEtale U.toScheme) (_ : IsGalois T) (_ : IsMulCommutative (Aut T)),
      normSubgroup q p hd hU T = H := by
  let z := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  obtain ⟨T, hT, ha, ht, -⟩ := Wiesend.Mixed.exists_abelian_cover p hU z
    (H.comap (φ)) (ho.preimage (wiesend q p hd hU).continuous)
  refine ⟨T, hT, ha, ?_⟩
  rw [normSubgroup, ht]
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro ha
    obtain ⟨b, rfl⟩ := (wiesend_quotient q p hd hU).surjective a
    exact ⟨b, ha, rfl⟩

/-- The open subgroups are exactly the norm groups, including those
arising from connected covers which are not Galois. -/
theorem norm_iff :
    (∃ W : FiniteEtale U.toScheme, ConnectedSpace W.left ∧ normSubgroup q p hd hU W = H) ↔
      IsOpen (H : Set C) := by
  constructor
  · rintro ⟨T, _, rfl⟩
    exact isOpen_normSubgroup q p hd hU T
  intro ho
  obtain ⟨T, _, _, ht⟩ := exists_abelian_norm q p hd hU H ho
  exact ⟨T, connectedSpace_left_of_isConnected T, ht⟩

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
