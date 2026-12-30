/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalCompactification
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRayConditions
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.HorizontalModulus
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.VerticalModulus

/-! # Restriction of a single ambient modulus to arithmetic curves

A completion remembers its map to the given compactification. Its ray
condition at every ideal is computed by pullback, so all intersection
multiplicities are retained. A power can be chosen for any one curve.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito

attribute [local instance] IsVariety.toIsIntegral

variable {X T : Scheme.{u}} {U : X.Opens} [IsIntegral T]
    {f : T ⟶ U.toScheme} {m : CurveModel T}

/-- A compactification of a curve in the given proper model, keeping track of the
precise inverse image of the open. -/
inductive CurveRestriction (f : T ⟶ U.toScheme) : CurveModel T → Type (u + 1)
  /-- A smooth proper completion of a vertical curve. -/
  | vertical (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
      {D : Scheme.{u}} [IsIntegral D] (d : D ⟶ Spec (.of (PrimeField v)))
      [SmoothOfRelativeDimension 1 d] [IsProper d] (j : T ⟶ D) [IsOpenImmersion j]
      [IsCurve (PrimeField v) (j ≫ d)] [SmoothOfRelativeDimension 1 (j ≫ d)]
      (g : D ⟶ X) (h : j ≫ g = f ≫ U.ι) (hg : g ⁻¹ᵁ U = j.opensRange) :
      CurveRestriction f (.vertical v (j ≫ d))
  /-- The spectrum of a ring of integers with the extension of the curve map. -/
  | horizontal (K : Type u) [Field K] [NumberField K]
      (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j] (g : Spec (.of (𝓞 K)) ⟶ X)
      (h : j ≫ g = f ≫ U.ι) (hg : g ⁻¹ᵁ U = j.opensRange) :
      CurveRestriction f (.horizontal K j)

namespace CurveRestriction

variable (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p]

include p in
theorem nonempty (f : T ⟶ U.toScheme) [IsFinite f] (m : CurveModel T) :
    Nonempty (CurveRestriction f m) := by
  cases m with
  | vertical v c =>
    obtain ⟨D, d, j, g, _, _, _, _, rfl, h, hg, _⟩ := exists_verticalCompactification p U c f
    exact ⟨.vertical v d j g h hg⟩
  | horizontal K j =>
    obtain ⟨g, ⟨h, hg⟩, _⟩ := existsUnique_horizontalCompactification p U K j f
    exact ⟨.horizontal K j g h hg⟩

/-- A choice of completion for a finite curve in the open part. -/
def ofFinite (f : T ⟶ U.toScheme) [IsFinite f] (m : CurveModel T) :
    CurveRestriction f m := Classical.choice (nonempty p f m)

variable (r : CurveRestriction f m)

/-- The subgroup of ray units at the pulled-back modulus. -/
def condition (I : Modulus U) : OpenAddSubgroup m.Group := by
  cases r with
  | vertical v d j g _ hg =>
    exact ⟨curveRayUnits (j ≫ d) (verticalModulus U d j g hg I), isOpen_curveRayUnits _ _⟩
  | horizontal K j g _ hg =>
    exact integerRayCondition K j.opensRange (horizontalModulus U K j g hg I)

theorem condition_mono : Monotone r.condition := by
  cases r with
  | vertical v d j g _ hg =>
    intro I J h
    exact curveRayUnits_antitone (j ≫ d) (verticalModulus_anti U d j g hg h)
  | horizontal K j g _ hg =>
    exact (integerRayCondition_mono K j.opensRange).comp (horizontalModulus_mono U K j g hg)

theorem powerCondition_antitone :
    Antitone (fun n => r.condition (boundaryPower U n)) :=
  fun _ _ h => r.condition_mono (boundaryPower_mono U h)

variable [IsNoetherian X] [IsIntegral U.toScheme] [IsNormal U.toScheme]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField)

include e in
/-- Along one fixed curve, ambient boundary powers realize a basis of
neighbourhoods of the identity when there are no real places. -/
theorem exists_powerCondition_le (W : OpenAddSubgroup m.Group) :
    ∃ n, r.condition (boundaryPower U n) ≤ W := by
  cases r with
  | vertical v d j g _ hg =>
    exact exists_verticalModulus_condition_le U d j g hg W
  | horizontal K j g _ hg =>
    have := isTotallyComplex_of_curve e f K j
    exact exists_horizontalModulus_condition_le U K j g hg W

end CurveRestriction

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
