/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.HenselianFrobeniusBound
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CurveFamilyTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusBoundFromLift
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
import Nyll.SchemeTheory.Morphisms.DominantPointPullback

/-! # Frobenius bounds for proper smooth curve families over normal bases -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Curves

section

variable {X S : Scheme.{u}} [IsIntegral S]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (ℓ : ℕ) [Fact ℓ.Prime]

variable (ha : ∀ U : S.Opens, genericPoint S ∈ U → ∀ [IsIntegral U.toScheme],
    IsNormalIntegral U.toScheme ∧ ∃ a : U.toScheme, Finite (U.toScheme.residueField a))

include ha in
/-- First spread a cover detecting characters modulo the prime.
This furnishes a Frobenius lift bounding the invariant primary characters
on one geometric generic fibre. The base can have arbitrary dimension. -/
theorem exists_curve_family_frobenius_lift_of_dense_finite_residue :
    ∃ (K : Type u) (_ : Field K) (w : Spec (.of K) ⟶ S) (_ : IsDominant w)
      (Y : Scheme.{u}) (q : Y ⟶ Spec (.of K)) (i : Y ⟶ X) (d : ℕ),
      IsPullback i q f w ∧ HasGeometricFrobeniusLift.{u, v} q ℓ d := by
  obtain ⟨U, hu, -, _, V, hV, h⟩ := exists_uniform_trivializer_of_proper_smooth_curve f ℓ
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨_, a, _⟩ := ha U hu
  obtain ⟨K, _, w, _, Y, q, i, d, hi, hl⟩ :=
    exists_frobenius_lift_over_generic_point.{u, v} (Limits.pullback.fst U.ι f) V ℓ h a
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.isOpen.dense ⟨_, hu⟩)
  exact ⟨K, inferInstance, w ≫ U.ι, inferInstance, Y, q, i ≫ Limits.pullback.snd U.ι f,
    d, hi.paste_horiz (IsPullback.of_hasPullback U.ι f).flip, hl⟩

include ha in
/-- After the second shrinking a finite quotient on the base detects
a conjugacy class with a common exponent bound, for any given section. -/
theorem exists_curve_family_frobenius_bound_of_dense_finite_residue :
    ∃ (U : S.Opens) (_ : genericPoint S ∈ U) (_ : IsAffineOpen U) (_ : IsIntegral U.toScheme)
      (_ : ConnectedSpace ↥(Limits.pullback U.ι f)) (d : ℕ),
      ∀ (s : U.toScheme ⟶ Limits.pullback U.ι f), s ≫ Limits.pullback.fst U.ι f = 𝟙 _ →
        ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (b : Spec (.of Ω) ⟶ U),
          HasFrobeniusBoundQuotient.{u, v} (Limits.pullback.fst U.ι f) b ℓ d := by
  obtain ⟨K, _, w, _, Y, q, i, d, hi, hl⟩ :=
    exists_curve_family_frobenius_lift_of_dense_finite_residue.{u, v} f ℓ ha
  obtain ⟨U, hu, ha, _, V, hV, h⟩ :=
    exists_uniform_trivializer_of_proper_smooth_curve f (ℓ ^ (d + 1))
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨t, i', _, _, hi'⟩ := exists_pullback_lift_of_dominant_point f w q i hi U.ι
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected (Limits.pullback.fst U.ι f)
  refine ⟨U, hu, ha, inferInstance, inferInstance, d, ?_⟩
  intro s hs Ω _ _ b
  exact hasFrobeniusBoundQuotient_of_arithmetic_lift (Limits.pullback.fst U.ι f) s hs b V
    ℓ d h t q i' hi' hl

end

variable {k : Type u} [Field k] [Finite k] {X S : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (ℓ : ℕ) [Fact ℓ.Prime]

include r in
private theorem exists_finite_residue (U : S.Opens) (hu : genericPoint S ∈ U)
    [IsIntegral U.toScheme] :
    IsNormalIntegral U.toScheme ∧ ∃ a : U.toScheme, Finite (U.toScheme.residueField a) := by
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  have := LocallyOfFiniteType.jacobsonSpace (U.ι ≫ r)
  obtain ⟨a, _, ha⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := U.toScheme)) isClosed_univ.isLocallyClosed
  exact ⟨Smooth.isNormalIntegral_of_isIntegral (U.ι ≫ r), a,
    (U.ι ≫ r).finite_residueField_of_closed ⟨a, ha⟩⟩

include r in
/-- First spread a cover detecting characters modulo the prime.
This furnishes a Frobenius lift bounding the invariant primary characters
on one geometric generic fibre. The base can have arbitrary dimension. -/
theorem exists_curve_family_frobenius_lift :
    ∃ (K : Type u) (_ : Field K) (w : Spec (.of K) ⟶ S) (_ : IsDominant w)
      (Y : Scheme.{u}) (q : Y ⟶ Spec (.of K)) (i : Y ⟶ X) (d : ℕ),
      IsPullback i q f w ∧ HasGeometricFrobeniusLift.{u, v} q ℓ d := by
  exact exists_curve_family_frobenius_lift_of_dense_finite_residue f ℓ (exists_finite_residue r)

include r in
/-- After the second shrinking a finite quotient on the base detects
a conjugacy class with a common exponent bound, for any given section. -/
theorem exists_curve_family_frobenius_bound :
    ∃ (U : S.Opens) (_ : genericPoint S ∈ U) (_ : IsAffineOpen U) (_ : IsIntegral U.toScheme)
      (_ : ConnectedSpace ↥(Limits.pullback U.ι f)) (d : ℕ),
      ∀ (s : U.toScheme ⟶ Limits.pullback U.ι f), s ≫ Limits.pullback.fst U.ι f = 𝟙 _ →
        ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (b : Spec (.of Ω) ⟶ U),
          HasFrobeniusBoundQuotient.{u, v} (Limits.pullback.fst U.ι f) b ℓ d := by
  exact exists_curve_family_frobenius_bound_of_dense_finite_residue f ℓ (exists_finite_residue r)

end HigherDimensionalClassFieldTheory.Curves
