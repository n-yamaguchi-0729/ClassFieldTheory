/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Ramification.UnramifiedRatFunc
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-! # Unramifiedness in a chosen rational parameter -/

public section

namespace AlgebraicCurve.RationalFunctionField

variable {k K F : Type*} [Field k] [IsAlgClosed k] [Field K]
    [Field F] [Algebra k F] [Algebra K F] [FiniteDimensional K F]
    [Algebra.IsSeparable K F]

/-- Apply Riemann–Hurwitz to a rational parametrization without changing
the original field extension or its degree. -/
theorem finrank_eq_one_of_unramified_parameter (e : RatFunc k ≃+* K)
    (φ : RatFunc k →ₐ[k] F) (he : ∀ t, φ t = algebraMap K F (e t))
    (h : φ.toRingHom.IsIntegral → ∀ w : Place k F, w.ramificationIndexAlong φ = 1) :
    Module.finrank K F = 1 := by
  let _ : Algebra (RatFunc k) K := e.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) F := algebraAlong φ
  have : IsScalarTower (RatFunc k) K F := IsScalarTower.of_algebraMap_eq he
  have : IsScalarTower k (RatFunc k) F := isScalarTower_along φ
  have : Module.Finite (RatFunc k) K :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) K) e.surjective
  have : Algebra.IsSeparable (RatFunc k) K := by
    constructor
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    exact isSeparable_algebraMap a
  have : Algebra.IsSeparable (RatFunc k) F := Algebra.IsSeparable.trans (RatFunc k) K F
  have : Module.Finite (RatFunc k) F := Module.Finite.trans K F
  have hint : φ.toRingHom.IsIntegral := fun x ↦ IsIntegral.of_finite (RatFunc k) x
  have hi : ∀ w : Place k F, w.ramificationIndex (RatFunc k) = 1 := h hint
  have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (finrank_eq_one_of_unramified hi)
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨RingHom.injective _, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := hb.2 x
  exact ⟨e a, (he a).symm⟩

end AlgebraicCurve.RationalFunctionField
