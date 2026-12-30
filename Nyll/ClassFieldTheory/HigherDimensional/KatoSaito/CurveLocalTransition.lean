/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveGluing
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsTransition

/-! # Relaxing a relative divisor on a smooth complete curve -/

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

omit [IsIntegral D] [IsProper d] [IsCurve k (j ≫ d)]
    [SmoothOfRelativeDimension 1 (j ≫ d)] in
theorem relaxDivisors_scalar (a : Additive (K)ˣ) :
    (relaxDivisors η θ).hom.app (op (baseObject D)) (P a) =
      scalarDivisor η J.val (baseObject D) a := by
  change ((principal η I.val ≫ relaxDivisors η θ).hom.app (op (baseObject D)))
    (rationalSection η (baseObject D) a) = _
  rw [principal_relaxDivisors]
  rfl

omit [SmoothOfRelativeDimension 1 (j ≫ d)] in
theorem localValue_relax (B : G) (w : V) :
    let _ : Algebra k K := β₀
    localValue d j J ((relaxDivisors η θ).hom.app (op (baseObject D)) B) w =
      mapModulusLocal τ w (localValue d j I B w) := by
  intro alg
  obtain ⟨a, ha⟩ := (stalk_germs d j I ((E).symm w)).1 B
  rw [(localValue_eq_mk_iff d j I B w a).mpr ha, mapModulusLocal_mk,
    localValue_eq_mk_iff d j J _ w a, ← relaxDivisors_scalar j h a]
  exact ha.map (relaxDivisors η θ)

theorem toModulusDivisors_relax (B : G) :
    let _ : Algebra k K := β₀
    (toModulusDivisors d j J ((relaxDivisors η θ).hom.app (op (baseObject D)) B)).toMul =
      mapModulusDivisors τ (toModulusDivisors d j I B).toMul := by
  intro alg
  apply Subtype.ext
  funext w
  exact localValue_relax d j h B w

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
