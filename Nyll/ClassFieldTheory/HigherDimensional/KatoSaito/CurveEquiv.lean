/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveGluing
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorQuotient
public meta import Nyll.SchemeTheory.Compat.KernelExact

/-! # Ray divisor classes and relative Nisnevich cohomology of a smooth proper curve -/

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

/-- The classical divisor group modulo the principal image. -/
abbrev RayDivisorClasses : Type u :=
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  ModulusClasses m₀

/-- A global divisor section viewed as a class modulo principal divisors. -/
def divisorClass : G →+ Additive (RayDivisorClasses d j I) := by
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  nyll_kernel_exact Diagonal.divisorClass («K» := K) (C := ↥(Δ)) η I.val
    (FunctionField.RayClass.diag m₀) (divisorEquiv d j I)

theorem divisorClass_apply (B : G) :
    (divisorClass d j I B).toMul = QuotientGroup.mk (toModulusDivisors d j I B).toMul := rfl

theorem divisorClass_surjective : Function.Surjective (divisorClass d j I) := by
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  nyll_kernel_exact Diagonal.divisorClass_surjective («K» := K) (C := ↥(Δ)) η I.val
    (FunctionField.RayClass.diag m₀) (divisorEquiv d j I)

/-- The ray divisor quotient computes the relative Nisnevich group. -/
def cohomologyEquiv : Additive (RayDivisorClasses d j I) ≃+ Classes I.val 1 := by
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  nyll_kernel_exact Diagonal.cohomologyEquiv («K» := K) (C := ↥(Δ)) η I.val
    (FunctionField.RayClass.diag m₀) (divisorEquiv d j I)
    (toModulusDivisors_scalar d j I)

theorem cohomologyEquiv_divisorClass (B : G) :
    cohomologyEquiv d j I (divisorClass d j I B) = divisorBoundary η I.val B := by
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  nyll_kernel_exact Diagonal.cohomologyEquiv_divisorClass («K» := K) (C := ↥(Δ)) η I.val
    (FunctionField.RayClass.diag m₀) (divisorEquiv d j I)
    (toModulusDivisors_scalar d j I) B

theorem cohomologyEquiv_symm_divisorBoundary (B : G) :
    (cohomologyEquiv d j I).symm (divisorBoundary η I.val B) = divisorClass d j I B :=
  (cohomologyEquiv d j I).symm_apply_eq.mpr (cohomologyEquiv_divisorClass d j I B).symm

theorem cohomologyEquiv_mk (y : (Δ)) :
    cohomologyEquiv d j I (Additive.ofMul (QuotientGroup.mk y)) =
      divisorBoundary η I.val ((divisorEquiv d j I).symm (Additive.ofMul y)) := by
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  nyll_kernel_exact Diagonal.cohomologyEquiv_mk («K» := K) (C := ↥(Δ)) η I.val
    (FunctionField.RayClass.diag m₀) (divisorEquiv d j I)
    (toModulusDivisors_scalar d j I) y

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
