/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveOrder

/-! # Single-place divisors under the sheaf-theoretic comparison -/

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

local notation "Δ" => @modulusDivisors k K _ _ β₀ m₀

/-- The section having the given local class at one place and zero elsewhere. -/
def modulusPointSection (x : closedPoints D) (a : (K)ˣ) : G :=
  let _ : Algebra k K := β₀
  (divisorEquiv d j I).symm (Additive.ofMul (modulusPoint m₀ (E x) (QuotientGroup.mk a)))

theorem pointSection_germs (x : closedPoints D) (a : (K)ˣ) :
    let B := modulusPointSection d j I x a
    (∀ z : D, z ≠ x.val → AgreeAtPoint F z B 0) ∧
      AgreeAtPoint F x.val B (P (Additive.ofMul a)) := by
  let _ : Algebra k K := β₀
  intro B
  have e : (toModulusDivisors d j I B).toMul = modulusPoint m₀ (E x) (QuotientGroup.mk a) :=
    congrArg Additive.toMul ((divisorEquiv d j I).apply_symm_apply _)
  constructor
  · intro z hz
    by_cases h : z = genericPoint D
    · subst z
      exact divisor_zero_generic d j I B
    let y : closedPoints D := ⟨z, AlgebraicCurve.isClosed_singleton_of_ne_genericPoint d z h⟩
    have hv : E y ≠ E x := fun he => hz (congrArg Subtype.val ((E).injective he))
    have hi : localValue d j I B (E y) = 1 :=
      (congrArg (modulusAt m₀ (E y)) e).trans
        (modulusAt_point_of_ne m₀ hv (QuotientGroup.mk a))
    have ht := (localValue_eq_one_iff d j I _ _).mp hi
    rw [Equiv.symm_apply_apply] at ht
    exact ht
  · have hi : localValue d j I B (E x) = QuotientGroup.mk a :=
      (congrArg (modulusAt m₀ (E x)) e).trans (modulusAt_point m₀ (E x) (QuotientGroup.mk a))
    have ht := (localValue_eq_mk_iff d j I B (E x) (Additive.ofMul a)).mp hi
    rw [Equiv.symm_apply_apply] at ht
    exact ht

variable [IsNoetherian D] [IsNormal D] [JacobsonSpace D]

local notation "y" x:max => Scheme.Hom.onClosedPoints (Scheme.Opens.ι j.opensRange) x

theorem cohomologyEquiv_modulusPoint (x : closedPoints j.opensRange.toScheme) (a : (K)ˣ) :
    let _ : Algebra k K := β₀
    let _ := Wiesend.curveFunctionField (j ≫ d)
    cohomologyEquiv d j I
      (Additive.ofMul (QuotientGroup.mk (modulusPoint m₀ (E (y x)) (QuotientGroup.mk a)))) =
      (E (y x)).ord a.val • interiorCycle (curvePointDegree (curve_height d)) I
        (ZeroCycle.point x) := by
  intro base fld
  obtain ⟨hs, hx⟩ := pointSection_germs d j I (y x) a
  rw [cohomologyEquiv_mk, openSourcePlaceEquiv_ord]
  exact divisorBoundary_interior (η) (curve_height d) I x (Additive.ofMul a)
    (modulusPointSection d j I (y x) a) hs hx

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
