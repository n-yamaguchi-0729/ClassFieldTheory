/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Divisors.BertiniAmpleSection
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

/-! # The dimension and finite étale covers of a smooth ample member -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Bertini

namespace AlgebraicGeometry

open scoped Scheme.Modules

variable (D : FamilyDivisors.{u, v}) (K : Type u) [Field K] [Algebra D.k K]
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyIntegral D.toBase]
    (hL : Scheme.Modules.IsAmple D.X D.L)
    {d : ℕ} (hd : topologicalKrullDim D.X = ((d + 2 : ℕ) : WithBot ℕ∞))
    (a : Fin (Module.finrank D.k D.V) → K)

include hd hL

/-- A smooth, nonzero ample member is geometrically integral and lowers
dimension by exactly one. Its inverse image in every connected finite étale
cover of the ambient scheme is still connected. -/
theorem specializedDivisor_of_smooth_of_ne_zero (hn : D.specializedSection K a ≠ 0)
    (hs : Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K)) :
    let j := (D.specializedDivisor K a).subschemeι
    GeometricallyIntegral (j ≫ D.baseChangeToSpec K) ∧
    topologicalKrullDim (D.specializedDivisor K a).subscheme = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
    ∀ {V : Scheme.{u}} (g : V ⟶ D.baseChange K) [IsFinite g] [Etale g] [ConnectedSpace V],
      ConnectedSpace ↑(pullback j g) := by
  intro j
  have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim D.X := by
    rw [hd]
    exact_mod_cast Nat.le_add_left 2 d
  have : Smooth (D.baseChangeToSpec K) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (D.isPullback_baseChange K) inferInstance
  have : IsProper (D.baseChangeToSpec K) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (D.isPullback_baseChange K) inferInstance
  have : GeometricallyIntegral (D.baseChangeToSpec K) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (D.isPullback_baseChange K) inferInstance
  have : IsIntegral (D.baseChange K) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (D.baseChangeToSpec K)
  have he := topologicalKrullDim_baseChange D.k K (D.baseChangeToX K)
    (D.baseChangeToSpec K) D.toBase (D.isPullback_baseChange K)
  have := geometricallyConnected_specializedDivisor D K hL h2 a
  have hi := Smooth.geometricallyIntegral_of_geometricallyConnected (j ≫ D.baseChangeToSpec K)
  have : IsIntegral (D.specializedDivisor K a).subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ D.baseChangeToSpec K)
  have : Nonempty (Stacks.Divisors.zeroScheme (D.baseChange K)
      ((Scheme.Modules.pullback (D.baseChangeToX K)).obj D.L)
      (D.specializedSection K a)).subscheme :=
    inferInstanceAs (Nonempty (D.specializedDivisor K a).subscheme)
  refine ⟨hi, ?_, ?_⟩
  · exact Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero
      (show D.baseChange K ⟶ (Stacks.Chow.fieldChowSituation K).S from D.baseChangeToSpec K)
      _ (D.specializedSection K a) hn (he.trans hd)
  · intro V g _ _ _
    exact connectedSpace_pullback_zeroScheme_of_finite_etale (D.baseChangeToSpec K)
      _ (isAmple_specializedDivisor_module D K hL) (h2.trans_eq he.symm)
      (D.specializedSection K a) g

end AlgebraicGeometry
