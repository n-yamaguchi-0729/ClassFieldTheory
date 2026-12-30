/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChangeCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharacters
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchTransition

/-! # The local evaluations are compatible when the modulus changes -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich
open ProCGroups.Abelian ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] open_cycle_jacobson instAddCommGroupAddInverseLimit
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)

open RingMilnor.Surface

variable [IsIntegral X] [IsNoetherian X] [JacobsonSpace X]
    (hd : topologicalKrullDim X = 2) {I J : Modulus U}
    (h : I ≤ J) (hI : I.val.support = U.compl) (hJ : J.val.support = U.compl)
    (x : Boundary I.val)


/-- Identify a boundary point for two moduli with the same full support. -/
abbrev changeBoundaryPoint : Boundary J.val :=
  ⟨x.val, (surface_support_iff J hJ _).mpr (outside_of_boundary I hI x)⟩

local notation "t" => modulusTransition q p h
local notation "χ" => surfaceCharacters q p hd I hI
local notation "ψ" => surfaceCharacters q p hd J hJ
local notation "y" => changeBoundaryPoint hI hJ x
local notation "B" => I.val.stalkIdeal x.val.val
local notation "C" => J.val.stalkIdeal x.val.val
local notation "k" => Scheme.IdealSheafData.stalkIdeal_mono h x.val.val

theorem modulusTransition_surfaceCharacters (r : InteriorPrime (B))
    (a : Additive (Kappa r.val)ˣ) :
    (t) ((χ) x r a) = (ψ) (y) (relaxPrime (k) r) a := by
  let w : Branch x.val.val := heightOnePrimeEquivCoheightOneGenerization x.val.val r.val
  let c := curveOfBranch (KatoSaito.Surface.coheight_closedPoint q hd) w
  exact modulusTransition_curveLocalSymbol q p h c (mem_of_interiorPrime I hI x r)
    w.property.2 x.val (outside_of_boundary I hI x) w.property.1
    ((stalkBranchEquiv x.val.val r.val).symm a)

theorem modulusTransition_branchEvaluation (a : BranchTerms (B)) :
    (t) (RingMilnor.Surface.branchEvaluation (B) ((χ) x) a) =
      RingMilnor.Surface.branchEvaluation (C) ((ψ) (y)) (relaxBranches (k) a) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of r b =>
    rw [← putBranch_eq_of, branchEvaluation_putBranch, relaxBranches_putBranch,
      branchEvaluation_putBranch, modulusTransition_surfaceCharacters]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

include hI hJ in
omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X] in
theorem relaxBranches_restrictResidues (a : Residues (X.presheaf.stalk x.val.val)) :
    relaxBranches (k) (restrictResidues (B) a) = restrictResidues (C) a := by
  apply DFinsupp.ext
  intro r
  have hr : ¬ (B) ≤ r.val.val.asIdeal := by
    intro he
    have ht := (Puncture.mem_support_iff I.val x.val.val r.val).mpr he
    exact (surface_support_iff I hI _).mp ht (mem_of_interiorPrime J hJ (y) r)
  rw [← includeBranches_apply _ r.val r.property, includeBranches_relax,
    includeBranches_apply _ r.val hr, restrictResidues_apply, restrictResidues_apply]

variable [IsNormal X]

attribute [local instance] IsNormal.stalk_normal

theorem modulusTransition_surfaceCharacter (a : K X.functionField 2) :
    (t) (surfaceCharacter I.val (χ) x a) = surfaceCharacter J.val (ψ) (y) a := by
  change (t) (RingMilnor.Surface.branchEvaluation (B) ((χ) x)
    (restrictResidues (B) (residues _ (stalkFunctionEquiv x.val.val a)))) = _
  rw [modulusTransition_branchEvaluation q p hd h hI hJ x,
    relaxBranches_restrictResidues h hI hJ]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
