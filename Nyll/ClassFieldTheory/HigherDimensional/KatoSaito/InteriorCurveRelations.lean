/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCurve

/-! # Principal cycles with modulus on a normal curve

The condition away from the open is tested in the relative local
terms. Inside the open it is the usual equality of multiplicities.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

open MilnorSupport RingMilnor Order

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hd : height (genericPoint X) = 1)
    (I : Modulus U) (hi : genericPoint X ∉ I.val.support)

local notation "Δ" => curveRelativeDifferential hd hi 1
local notation "E" => curvePointDegree (U := U) hd
local notation "F" => relativeMilnor (Subtype.val I) 1

theorem curveInteriorCycle_principal_iff (a : ZeroCycle U.toScheme) :
    interiorCycle E I a = 0 ↔
    ∃ f : K X.functionField 1,
      (∀ y : closedPoints X, y.val ∉ U → Δ f y = 0) ∧
      ∀ x : closedPoints U.toScheme,
        let := dvr_closedPoint hd (U.ι.onClosedPoints x)
        intEquiv _ (stalkResidue (U.ι.onClosedPoints x).val 0 f) = a x := by
  rw [curveInteriorCycle_eq_zero_iff hd I hi]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(unitsEquiv X.functionField).symm (Additive.ofMul f), ?_, ?_⟩
    · intro y hy
      rw [hf, interiorCycleLift_outside E I y hy]
    intro x dvr
    rw [← curvePointDegree_differential hd I hi x, hf, interiorCoordinate_lift]
  rintro ⟨f, hf, hx⟩
  obtain ⟨b, hb⟩ := (mem_interiorCycleLift_range_iff E I (Δ f)).mpr hf
  have h : b = a := by
    ext x
    rw [← interiorCoordinate_lift E I x b, hb, curvePointDegree_differential hd I hi]
    exact hx x
  refine ⟨(unitsEquiv X.functionField f).toMul, ?_⟩
  change Δ ((unitsEquiv X.functionField).symm (unitsEquiv X.functionField f)) = _
  rw [AddEquiv.symm_apply_apply, ← hb, h]

theorem curveInteriorCycle_surjective_iff :
    Function.Surjective (interiorCycle E I) ↔
    ∀ b : ⨁ y : closedPoints X, PointH F y.val 1,
      ∃ f : K X.functionField 1, ∀ y : closedPoints X, y.val ∉ U → Δ f y = b y := by
  have he : (Δ).range = (coniveauDifferential F 0).range := by
    rw [curveRelativeDifferential_range, curveDifferential_range]
  rw [interiorCycle_surjective_iff_move (curve_dimension hd)]
  constructor
  · intro h b
    obtain ⟨c, hc⟩ := h b
    have hr : coniveauDifferential F 0 c ∈ (Δ).range := by
      rw [he]
      exact ⟨c, rfl⟩
    obtain ⟨f, hf⟩ := hr
    exact ⟨f, fun y hy => (congrArg (fun v => v y) hf).trans (hc y hy)⟩
  intro h b
  obtain ⟨f, hf⟩ := h b
  have hr : Δ f ∈ (coniveauDifferential F 0).range := by
    rw [← he]
    exact ⟨f, rfl⟩
  obtain ⟨c, hc⟩ := hr
  exact ⟨c, fun y hy => (congrArg (fun v => v y) hc).trans (hf y hy)⟩

end HigherDimensionalClassFieldTheory.KatoSaito
