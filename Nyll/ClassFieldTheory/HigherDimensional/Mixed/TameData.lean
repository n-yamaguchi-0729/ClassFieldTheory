/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataAbelian
public import Nyll.SchemeTheory.Morphisms.BirationalSource

/-! # Absolute tameness for nonabelian covering data

Test the generic extension at the places of its function field.
We allow all identifications of the function field with the generic
point. A dominant preimmersion from a field is precisely such an
identification. In particular, no ramified change of field enters
the definition. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

variable [IsIntegral T] {z : Spec (.of Ω) ⟶ T}

/-- Absolute tameness of the generic extension on a single curve.
In positive characteristic we use the actual wild inertia at each
point of a smooth model. In characteristic zero we use positive
upper groups at every finite place. -/
structure TameCurveQuotient (N : OpenNormalSubgroup π₁ᵉᵗ(z)) : Prop where
  /-- All valuations on geometric function fields, including the boundary. -/
  geometric : ∀ {k : Type u} [Field k] [Finite k] {U B : Scheme.{u}}
    [IsIntegral U] [IsIntegral B] (d : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (j : U ⟶ B) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (x : Spec U.functionField ⟶ T) [IsDominant x] [IsPreimmersion x]
    (s : fiber ((ξ₀ U.functionField) ≫ x) ≅ fiber z) (v : closedPoints B),
    localWildImage d j v ≤ (pointSubgroup N x s).toSubgroup
  /-- All finite places on number fields. Real places are allowed to ramify. -/
  arithmetic : ∀ (K : Type u) [Field K] [NumberField K] (x : Spec (.of K) ⟶ T)
    [IsDominant x] [IsPreimmersion x] (s : fiber ((ξ₀ K) ≫ x) ≅ fiber z)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    Arithmetic.TameAt K v (pointSubgroup N x s).toSubgroup

/-- The absolute tame condition in §3 tests only closed curves in the
original scheme. -/
def CoveringData.IsTame (A : CoveringData p) : Prop :=
  ∀ C : ClosedCurve p, TameCurveQuotient (A.curve C)

variable {N : OpenNormalSubgroup π₁ᵉᵗ(z)}

/-- Birational pullback preserves the generic tests. It suffices that
the map preserve presentations of the generic point. -/
theorem TameCurveQuotient.pull (h : TameCurveQuotient N) [IsIntegral Y]
    (i : Y ⟶ T) [IsDominant i] (y : Spec (.of L) ⟶ Y) (s : fiber (y ≫ i) ≅ fiber z)
    (hη : ∀ {E : Type u} [Field E] (e : Spec (.of E) ⟶ Y) [IsDominant e]
      [IsPreimmersion e], IsPreimmersion (e ≫ i)) :
    TameCurveQuotient (coverSubgroup N i y s) where
  geometric {_} _ _ {U _} _ _ d _ j _ _ x _ _ a v := by
    have := hη x
    let b := (nonempty_fiber_iso ((ξ₀ U.functionField) ≫ x ≫ i) z).some
    rw [← pointSubgroup_comp N i y s x a b]
    exact h.geometric d j (x ≫ i) b v
  arithmetic K _ _ x _ _ a v := by
    have := hη x
    let b := (nonempty_fiber_iso ((ξ₀ K) ≫ x ≫ i) z).some
    rw [← pointSubgroup_comp N i y s x a b]
    exact h.arithmetic K (x ≫ i) b v

/-- The subgroup pulled back from a normalized image curve is tame
when the generic point of the test curve embeds in the ambient scheme. -/
theorem CoveringData.IsTame.test {A : CoveringData p} (h : A.IsTame) (m : CurveModel T)
    (i : T ⟶ X) [LocallyOfFiniteType i] [LocallyQuasiFinite i] [QuasiCompact i] [IsSeparated i]
    (hη : ∀ {E : Type u} [Field E] (e : Spec (.of E) ⟶ T) [IsDominant e]
      [IsPreimmersion e], IsPreimmersion (e ≫ i))
    (hN : (A.points.rule.pull i).Fits N) : TameCurveQuotient N := by
  obtain ⟨C, j, _, _, he⟩ := exists_normalized_closure m p i
  let s := (nonempty_fiber_iso (z ≫ j) C.model.generic).some
  have h' : (A.points.rule.pull i).Fits (coverSubgroup (A.curve C) j z s) := by
    rw [← he, ← SplittingRule.pull_comp]
    exact SplittingRule.Fits.pull (A.fits_curve C) j z s
  have := m.normal
  rw [SplittingRule.Fits.unique hN (dense_fieldFrobeniusElements_normal (i ≫ p) z) h']
  apply (h C).pull j z s
  intro E _ e _ _
  have : IsPreimmersion ((e ≫ j) ≫ C.inclusion) := by
    rw [Category.assoc, he]
    exact hη e
  exact isPreimmersion_of_field_comp _ C.inclusion

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
