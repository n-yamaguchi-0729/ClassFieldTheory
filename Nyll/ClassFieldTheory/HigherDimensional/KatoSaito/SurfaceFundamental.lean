/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceBoundaryDescent
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceDescentLimit

/-! # Reciprocity for the relative second cohomology of an arithmetic surface

The reciprocal map is the cycle map on Frobenius classes. Its inverse
is provided by cofinality of the kernels at the finite stages. -/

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
local notation "hs" => fun I => interiorCycle_surjective_of_isIntegral q hd hU I
local notation "D" => fun I hI => surface_boundaryDescent q p hd hU I hI hA

include hA in
theorem exists_interiorCycle_ker_le_modulusRelations (J : Modulus U) :
    ∃ I, (interiorCycle e I).ker ≤ modulusRelations q p J :=
  exists_interiorCycle_ker_le_of_descent q p hd hU (D) J

include hA ι in
theorem cofinal : (cycleFamily p g ht hr).Cofinal :=
  cofinal_of_descent q p hd hU (D) ι hr

include hA ι in
theorem hasConductors : (cycleFamily p g ht hr).HasConductors :=
  ((cycleFamily p g ht hr).cofinal_iff_hasConductors hU).mp (cofinal q p hd hU hA ι)

/-- The Kato–Saito reciprocity isomorphism in dimension two. -/
def reciprocity : classGroup U 2 ≃ₜ+ B :=
  (cycleFamily p g ht hr).reciprocityEquiv seq (fun i => (hs) (OrderDual.ofDual i))
    (cofinal q p hd hU hA ι)

local notation "R" => reciprocity q p hd hU hA ι z

theorem reciprocity_symm (a : B) : (R).symm a = galois q p hd hU z a := rfl

theorem reciprocity_symm_artin (a : ZeroCycle U.toScheme) :
    (R).symm (Wiesend.Mixed.artin p z a) = cycle q hd hU a :=
  galois_artin q p hd hU z a

theorem reciprocity_cycle (a : ZeroCycle U.toScheme) :
    (R) (cycle q hd hU a) = Wiesend.Mixed.artin p z a :=
  by rw [← reciprocity_symm_artin q p hd hU hA ι z a, ContinuousAddEquiv.apply_symm_apply]

theorem reciprocity_point (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (R) (cycle q hd hU (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  (reciprocity_cycle q p hd hU hA ι z _).trans (Wiesend.Mixed.artin_point p z x)

theorem reciprocity_symm_frobenius (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (R).symm (Additive.ofMul (closedPointFrobenius z x)) = cycle q hd hU (ZeroCycle.point x) := by
  intro
  rw [← reciprocity_point q p hd hU hA ι z x, ContinuousAddEquiv.symm_apply_apply]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
