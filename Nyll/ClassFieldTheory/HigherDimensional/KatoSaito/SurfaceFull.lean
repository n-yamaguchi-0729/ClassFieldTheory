/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceChow
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.TrivialModulus
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenCycle
public import Nyll.SchemeTheory.Cycles.Zero.PushCoordinates

/-! # The Kato–Saito limit with empty boundary on an arithmetic surface -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open MilnorSupport RingMilnor
open scoped DirectSum

attribute [local instance] Scheme.smallNisnevichGrothendieck
    isIntegral_integralComponentAt Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable [IsNoetherian X] [IsNormal X] (hX : IsRegular X)

local notation "F" => absolute (symbolsFunctor 2) X
local notation "T" => (⊤ : X.IdealSheafData)
local notation "W" => (⊤ : X.Opens)
local notation "ι" => CategoryTheory.Limits.kernel.ι (reduce (symbolsFunctor 2) T)

variable [JacobsonSpace X]

variable {U : X.Opens} (hU : IsRegular U.toScheme)

local notation "e" => pointDegree p hd hU

/-- Forgetting the boundary extends the zero-cycle by zero. -/
theorem closedCyclesEquiv_interior (a : ZeroCycle U.toScheme) :
    closedCyclesEquiv p hd hX
      (localSumMap ι 2 (interiorCycleLift e (trivialModulus U) a)) =
      ZeroCycle.push U.ι a := by
  ext y
  by_cases hy : y.val ∈ U
  · obtain ⟨x, rfl⟩ := exists_open_closedPoint U y hy
    rw [ZeroCycle.push_apply_onClosedPoints]
    exact interiorCoordinate_lift e (trivialModulus U) x a
  rw [ZeroCycle.push_apply_of_notMem_range _ _ _ (fun h => hy (by
    obtain ⟨x, h⟩ := h
    exact h ▸ x.property))]
  let := ((isRegular_iff_regular_stalks X).mp hX).2 y.val
  rw [closedCyclesEquiv_apply]
  change Puncture.pointOrder (coheight_closedPoint p hd y)
    (pointMap ι y.val 2 (interiorCycleLift e (trivialModulus U) a y)) = 0
  rw [interiorCycleLift_outside e _ y hy]
  exact (congrArg (Puncture.pointOrder (coheight_closedPoint p hd y))
    (map_zero (pointMap ι y.val 2))).trans (map_zero _)

theorem topClassesEquiv_interior (a : ZeroCycle U.toScheme) :
    topClassesEquiv X 2 (interiorCycle e (trivialModulus U) a) =
      absoluteCycle p hd hX (ZeroCycle.push U.ι a) := by
  rw [absoluteCycle, AddMonoidHom.comp_apply,
    ← closedCyclesEquiv_interior p hd hX hU a, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  exact topClassesEquiv_local X 2 _

/-- The cycle map to the projective limit for the whole surface. -/
def fullCycle : ZeroCycle X →+ classGroup W 2 :=
  (topProjectionEquiv X 2).symm.toAddMonoidHom.comp
    ((topClassesEquiv X 2).symm.toAddMonoidHom.comp (absoluteCycle p hd hX))

omit [JacobsonSpace X] in
theorem topProjectionEquiv_fullCycle (a : ZeroCycle X) :
    topClassesEquiv X 2 (topProjectionEquiv X 2 (fullCycle p hd hX a)) =
      absoluteCycle p hd hX a := by
  change topClassesEquiv X 2 (topProjectionEquiv X 2 ((topProjectionEquiv X 2).symm
    ((topClassesEquiv X 2).symm _))) = _
  rw [ContinuousAddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem fullCycle_eq_interiorCycleLimit (hr : IsRegular (W).toScheme)
    (a : ZeroCycle (W).toScheme) :
    fullCycle p hd hX (ZeroCycle.push (W).ι a) = interiorCycleLimit (pointDegree p hd hr) a := by
  apply (topProjectionEquiv X 2).injective
  apply (topClassesEquiv X 2).injective
  rw [topProjectionEquiv_fullCycle, topProjectionEquiv_apply, projection_interiorCycleLimit,
    topClassesEquiv_interior p hd hX hr]

variable [QuasiCompact p]

/-- Comparison in both directions, with no choice of modulus left in the source. -/
def fullChowEquiv : classGroup W 2 ≃+ IntegerChowZero p :=
  (topProjectionEquiv X 2).toAddEquiv.trans
    ((topClassesEquiv X 2).trans (chowEquiv p hd hX))

theorem fullChowEquiv_cycle (a : ZeroCycle X) :
    fullChowEquiv p hd hX (fullCycle p hd hX a) = IntegerChowZero.classOf p a := by
  change chowEquiv p hd hX (topClassesEquiv X 2
    (topProjectionEquiv X 2 (fullCycle p hd hX a))) = _
  rw [topProjectionEquiv_fullCycle, chowEquiv_cycle]

theorem fullChowEquiv_symm_classOf (a : ZeroCycle X) :
    (fullChowEquiv p hd hX).symm (IntegerChowZero.classOf p a) = fullCycle p hd hX a :=
  (fullChowEquiv p hd hX).symm_apply_eq.mpr (fullChowEquiv_cycle p hd hX a).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
