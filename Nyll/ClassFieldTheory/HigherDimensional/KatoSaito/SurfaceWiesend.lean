/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFull
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.KatoSaito

/-! # Empty-boundary comparison with the Wiesend quotient -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))

local notation "W" => (⊤ : X.Opens)

theorem discreteTopology_fullClassGroup (X : Scheme.{u}) (n : ℕ) :
    DiscreteTopology (classGroup (⊤ : X.Opens) n) :=
  DiscreteTopology.of_continuous_injective (topProjectionEquiv X n).continuous
    (topProjectionEquiv X n).injective

variable [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable (hd : topologicalKrullDim X = 2) [IsNoetherian X] [IsNormal X] (hX : IsRegular X)
    [JacobsonSpace X]

/-- The empty-boundary group is the Wiesend quotient by all boundary terms. -/
def fullWiesendEquiv : classGroup W 2 ≃ₜ+ (Mixed.Classes p ⧸ Mixed.boundary p) := by
  let := discreteTopology_fullClassGroup X 2
  let := QuotientAddGroup.discreteTopology (Mixed.isOpen_boundary p)
  exact ⟨(fullChowEquiv p hd hX).trans (Mixed.chowEquiv p).symm,
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩

theorem fullWiesendEquiv_cycle (a : ZeroCycle X) :
    fullWiesendEquiv p hd hX (fullCycle p hd hX a) = QuotientAddGroup.mk (Mixed.cycles p a) := by
  change (Mixed.chowEquiv p).symm (fullChowEquiv p hd hX (fullCycle p hd hX a)) = _
  rw [fullChowEquiv_cycle, Mixed.chowEquiv_symm_classOf]

theorem fullWiesendEquiv_symm_cycles (a : ZeroCycle X) :
    (fullWiesendEquiv p hd hX).symm (QuotientAddGroup.mk (Mixed.cycles p a)) =
      fullCycle p hd hX a :=
  (fullWiesendEquiv p hd hX).symm_apply_eq.mpr (fullWiesendEquiv_cycle p hd hX a).symm

include p hd hX in
omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNormal X] [JacobsonSpace X] in
/-- Finiteness of the empty-boundary class group for a dominant regular surface. -/
theorem finite_fullClassGroup [IsDominant p] : Finite (classGroup W 2) := by
  have := p.arithmetic_noetherian
  have := p.arithmetic_jacobson
  have := isNormal_of_isRegular X hX
  have := Mixed.finite_integerChowZero p hX
  exact Finite.of_injective _ (fullChowEquiv p hd hX).injective

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
