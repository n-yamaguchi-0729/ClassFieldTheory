/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.RationalCurveDegree
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionField
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Mathlib.CategoryTheory.Galois.Prorepresentability

/-! # The geometric fundamental group of a proper rational curve -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open TopologicalSpace AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} [Field k] [IsAlgClosed k] (M : CurveModel k (RatFunc k))

/-- A finite étale Galois cover has trivial deck transformation group.
The identification of its cardinality uses the generic function field. -/
theorem subsingleton_aut_finiteEtale_rational (V : FiniteEtale M.C) [PreGaloisCategory.IsGalois V] :
    Subsingleton (Aut V) := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsNormalIntegral M.C := Smooth.isNormalIntegral_of_isIntegral M.toBase
  have := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have h : Nat.card (Aut V) = 1 :=
    (natCard_finiteEtaleAut_eq_finrank_functionField_of_isGalois V inferInstance).trans
      (finrank_finiteEtale_rational M V)
  exact (Nat.card_eq_one_iff_unique.mp h).1

/-- The geometric étale fundamental group of a proper rational curve is
trivial, including in positive characteristic. -/
theorem subsingleton_fundamentalGroup_ratFunc {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ M.C) : Subsingleton π₁ᵉᵗ(x) := by
  constructor
  intro σ τ
  have he : Aut.toEnd σ = Aut.toEnd τ := by
    apply (endEquivAutGalois (fiber x)).injective
    apply AutGalois.ext
    intro A
    exact (subsingleton_aut_finiteEtale_rational M A.obj).elim _ _
  exact Aut.ext (Iso.ext (congrArg End.asHom he))

end EtaleFundamentalGroups
