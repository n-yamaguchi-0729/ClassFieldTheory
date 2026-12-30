/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveLocalTransition
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveEquiv

/-! # Both directions of the divisor comparison are natural in the modulus -/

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
    {I J : Modulus j.opensRange} (h : I ≤ J)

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

local notation "Δ" => @modulusDivisors k K _ _ β₀ m₀

local notation "θ" => (@id (Subtype.val I ≤ Subtype.val J) h)
local notation "τ" => curvePlaceModulus_anti d j h

theorem divisorClass_relax (B : G) :
    let _ : Algebra k K := β₀
    let _ := Wiesend.curveFunctionField (j ≫ d)
    (divisorClass d j J ((relaxDivisors η θ).hom.app (op (baseObject D)) B)).toMul =
      mapModulusClasses τ (divisorClass d j I B).toMul := by
  intro alg fld
  rw [divisorClass_apply, toModulusDivisors_relax d j h, divisorClass_apply,
    mapModulusClasses_mk]

theorem transition_cohomologyEquiv (a : Additive (RayDivisorClasses d j I)) :
    let _ : Algebra k K := β₀
    let _ := Wiesend.curveFunctionField (j ≫ d)
    transition θ 1 (cohomologyEquiv d j I a) =
      cohomologyEquiv d j J (Additive.ofMul (mapModulusClasses τ a.toMul)) := by
  intro alg fld
  obtain ⟨B, rfl⟩ := divisorClass_surjective d j I a
  rw [cohomologyEquiv_divisorClass, transition_divisorBoundary,
    ← divisorClass_relax d j h, ofMul_toMul, cohomologyEquiv_divisorClass]

theorem cohomologyEquiv_symm_transition (b : Classes I.val 1) :
    let _ : Algebra k K := β₀
    let _ := Wiesend.curveFunctionField (j ≫ d)
    ((cohomologyEquiv d j J).symm (transition θ 1 b)).toMul =
      mapModulusClasses τ ((cohomologyEquiv d j I).symm b).toMul := by
  intro alg fld
  obtain ⟨a, rfl⟩ := (cohomologyEquiv d j I).surjective b
  rw [transition_cohomologyEquiv d j h, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
