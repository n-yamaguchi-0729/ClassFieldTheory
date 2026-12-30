/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveTransition
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePower
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsReduction

/-! # Classical ray groups and relative cohomology at each ideal on the completion -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

open AlgebraicCurve EtaleFundamentalGroups.Inertia Wiesend.Mixed IsLocalRing

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (I : Modulus j.opensRange)

local notation "E" => openSourcePlaceEquiv d j
local notation "K" => T.functionField
local notation "η" => T.fromSpecStalk (genericPoint T) ≫ j

attribute [local instance] dominant_open_generic

local notation "F" => divisorSheaf η I.val
local notation "P" => scalarDivisor η I.val (baseObject D)
local notation "G" => globalDivisors η I.val

open FunctionField.RayClass

local notation "β₀" => RingHom.toAlgebra (baseToFunctionField (j ≫ d))
local notation "V" => (@Place k K _ _ β₀)
local notation "m₀" => curvePlaceModulus d j I
local notation "ξ" w:max => Subtype.val (Equiv.symm E w)
local notation "A" w:max => ((K)ˣ ⧸ @congruenceAt k K _ _ β₀ m₀ w)

variable [SmoothOfRelativeDimension 1 (j ≫ d)]

open Wiesend
local notation "c" => j ≫ d

/-- The classical ray group at the actual pulled-back orders is
isomorphic to the first relative Nisnevich cohomology group. -/
def rayCohomologyEquiv : CurveRayClasses c m₀ ≃+ Classes I.val 1 :=
  let _ : Algebra k K := β₀
  let _ := curveFunctionField c
  (modulusRayEquiv m₀).symm.toAdditive.trans (cohomologyEquiv d j I)

theorem rayCohomologyEquiv_idele :
    let _ : Algebra k K := β₀
    let _ := curveFunctionField c
    ∀ a : FunctionField.IdeleGroup k K,
      rayCohomologyEquiv d j I
        (Additive.ofMul (QuotientGroup.mk (FunctionField.IdeleClassGroup.mk a))) =
      cohomologyEquiv d j I (Additive.ofMul (toModulusClasses m₀ a)) := by
  intro alg fld a
  exact congrArg (fun x => cohomologyEquiv d j I (Additive.ofMul x))
    (modulusRayEquiv_symm_mk m₀ a)

theorem rayCohomologyEquiv_map (a : CurveClasses c) :
    let _ : Algebra k K := β₀
    let _ := curveFunctionField c
    rayCohomologyEquiv d j I (curveRayMap c m₀ (curvePlaceModulus_interior d j I) a) =
      cohomologyEquiv d j I (Additive.ofMul (modulusReduction (closedPointPlace c) m₀
        (curvePlaceModulus_interior d j I) a.toMul)) := by
  intro alg fld
  apply congrArg (fun x => cohomologyEquiv d j I (Additive.ofMul x))
  exact (modulusRayEquiv m₀).symm_apply_eq.mpr
    (modulusRayEquiv_reduction (closedPointPlace c) m₀
      (curvePlaceModulus_interior d j I) a.toMul).symm

variable {I} {J : Modulus j.opensRange} (h : I ≤ J)

local notation "θ" => (@id (Subtype.val I ≤ Subtype.val J) h)
local notation "τ" => curvePlaceModulus_anti d j h

theorem transition_rayCohomologyEquiv (a : CurveRayClasses c m₀) :
    transition θ 1 (rayCohomologyEquiv d j I a) =
      rayCohomologyEquiv d j J (curveRayTransition c τ a) := by
  let _ : Algebra k K := β₀
  let _ := curveFunctionField c
  unfold rayCohomologyEquiv
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, transition_cohomologyEquiv d j h]
  exact congrArg (fun x => cohomologyEquiv d j J (Additive.ofMul x))
    (mapModulusClasses_modulusRayEquiv_symm τ a.toMul)

theorem rayCohomologyEquiv_symm_transition (b : Classes I.val 1) :
    (rayCohomologyEquiv d j J).symm (transition θ 1 b) =
      curveRayTransition c τ ((rayCohomologyEquiv d j I).symm b) := by
  obtain ⟨a, rfl⟩ := (rayCohomologyEquiv d j I).surjective b
  rw [transition_rayCohomologyEquiv d j h, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
