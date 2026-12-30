/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceComponent
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceUnitJets

/-! # Reciprocity for an arithmetic surface with an ample line bundle

The ample line bundle supplies a common affine neighbourhood of each
finite set in the compactification. Its choice does not affect the map.
-/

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
attribute [local instance] instAddCommGroupAddInverseLimit open_cycle_jacobson

variable [IsIntegral U.toScheme] [IsDominant p]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (hM : Stacks.Ample.IsAmple X M)
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "A" => hasCommonAffine_of_ample M hM
local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

/-- Kato–Saito reciprocity on the regular open of a normal proper
arithmetic surface equipped with an ample line bundle. -/
def reciprocityOfAmple : classGroup U 2 ≃ₜ+ B :=
  reciprocity q p hd hU (A) ι z

local notation "R" => reciprocityOfAmple q p hd hU M hM ι z

theorem reciprocityOfAmple_eq (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    (hN : Stacks.Ample.IsAmple X N) : (R) = reciprocityOfAmple q p hd hU N hN ι z := rfl

@[simp]
theorem reciprocityOfAmple_cycle (a : ZeroCycle U.toScheme) :
    (R) (cycle q hd hU a) = Wiesend.Mixed.artin p z a :=
  reciprocity_cycle q p hd hU (A) ι z a

@[simp]
theorem reciprocityOfAmple_symm_artin (a : ZeroCycle U.toScheme) :
    (R).symm (Wiesend.Mixed.artin p z a) = cycle q hd hU a :=
  reciprocity_symm_artin q p hd hU (A) ι z a

@[simp high]
theorem reciprocityOfAmple_point (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (R) (cycle q hd hU (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  reciprocity_point q p hd hU (A) ι z x

@[simp]
theorem reciprocityOfAmple_symm_frobenius (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (R).symm (Additive.ofMul (closedPointFrobenius z x)) = cycle q hd hU (ZeroCycle.point x) :=
  reciprocity_symm_frobenius q p hd hU (A) ι z x

@[simp]
theorem reciprocityOfAmple_wiesend (a : Wiesend.Mixed.Classes p) :
    (R) (wiesend q p hd hU a) = Wiesend.Mixed.reciprocity p z a :=
  reciprocity_wiesend q p hd hU (A) ι z a

@[simp]
theorem reciprocityOfAmple_symm_reciprocity (a : Wiesend.Mixed.Classes p) :
    (R).symm (Wiesend.Mixed.reciprocity p z a) = wiesend q p hd hU a :=
  reciprocity_symm_reciprocity q p hd hU (A) ι z a

@[simp]
theorem reciprocityOfAmple_henselian (a : HenselianClasses p) :
    (R) (henselian q p hd hU a) = henselianReciprocity p z a :=
  reciprocity_henselian q p hd hU (A) ι z a

@[simp]
theorem reciprocityOfAmple_symm_henselianReciprocity (a : HenselianClasses p) :
    (R).symm (henselianReciprocity p z a) = henselian q p hd hU a :=
  reciprocity_symm_henselianReciprocity q p hd hU (A) ι z a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
