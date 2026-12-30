/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticOrder
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonModulus

/-! # Arithmetic divisors and the coniveau map at an interior point -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich IsDedekindDomain
open HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open TopologicalSpace EtaleFundamentalGroups Stacks.Chow
open scoped nonZeroDivisors

variable (K : Type u) [Field K] [NumberField K]

local notation "R" => 𝓞 K
local notation "V" => HeightOneSpectrum R
local notation "ξ" v:max => PrimeSpectrum.mk (HeightOneSpectrum.asIdeal v)
  (HeightOneSpectrum.isPrime v)
local notation "X" => Spec (CommRingCat.of R)
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))

attribute [local instance] Affine.dominant_spec_fraction dominant_fraction
attribute [local instance] jacobson_spec_integers
attribute [local instance] IsNormalIntegral.isNormal

variable {U : (Spec (CommRingCat.of (𝓞 K))).Opens}
    (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)

local notation "W" => places K (U : Set (Spec (CommRingCat.of (𝓞 K))))
local notation "BI" => BoundaryIdeal K W
local notation "M" => boundaryIdealOrderIso K U hU

theorem arithmeticEquiv_modulusPoint (i : BI) (x : closedPoints U.toScheme) (v : V)
    (hv : U.ι x.val = ξ v) (a : Kˣ) :
    arithmeticEquiv K i.val i.property.1
      (Additive.ofMul (QuotientGroup.mk (modulusPoint K i.val v (QuotientGroup.mk a)))) =
      -WithZero.log (v.valuation K a.val) •
        interiorCycle (curvePointDegree (integer_height K)) (M i) (ZeroCycle.point x) := by
  let _ : IsPreimmersion η := IsPreimmersion.of_isLocalization (𝓞 K)⁰
  obtain ⟨hs, hx⟩ := integerSection_germs K i.val i.property.1 v a
  have he : (U.ι.onClosedPoints x).val = ξ v := hv
  rw [← he] at hs hx
  have hh := divisorBoundary_interior (η) (integer_height K) (M i) x (Additive.ofMul a)
    (integerPointSection K i.val i.property.1 v a) hs hx
  have hq : genericFieldSourceRingEquiv (η) = specFunctionFieldEquiv (CommRingCat.of R) K :=
    genericFieldSourceRingEquiv_fraction (L := K) (CommRingCat.of R)
  rw [hq, he, ord_spec_dedekind] at hh
  rw [arithmeticEquiv_mk]
  exact hh

end HigherDimensionalClassFieldTheory.KatoSaito
