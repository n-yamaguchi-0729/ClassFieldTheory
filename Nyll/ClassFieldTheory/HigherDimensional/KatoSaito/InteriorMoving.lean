/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCoordinates

/-! # Eliminating the boundary in the coniveau presentation

Generation by the open is equivalent to simultaneous approximation of
closed-point contributions along its complement. Relations on the open
are exactly the coniveau boundaries that vanish on this complement.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

variable [JacobsonSpace X] [IsNoetherian X] {n : ℕ}
    (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (e : ∀ x : closedPoints U.toScheme, InteriorPointH x (n + 1) ≃+ ℤ)
    (I : Modulus U)

local notation "F" => relativeMilnor I.val (n + 1)
local notation "δ" => coniveauDifferential F n

include hd in
theorem interiorCycle_surjective_iff_move :
    Function.Surjective (interiorCycle e I) ↔
    ∀ b : ⨁ y : closedPoints X, PointH F y.val (n + 1),
      ∃ c : ⨁ p : PointOne X, PointH F p.val n,
        ∀ y : closedPoints X, y.val ∉ U → δ c y = b y := by
  constructor
  · intro h b
    obtain ⟨a, c, hc⟩ := (classesLocalMap_mem_interiorCycle_range hd e I b).mp (h _)
    refine ⟨c, fun y hy => ?_⟩
    rw [hc, DFinsupp.sub_apply, interiorCycleLift_outside e I y hy, sub_zero]
  intro h z
  obtain ⟨b, rfl⟩ := classesLocalMap_surjective I.val hd z
  obtain ⟨c, hc⟩ := h b
  have hr : b - δ c ∈ (interiorCycleLift e I).range := by
    apply (mem_interiorCycleLift_range_iff e I _).mpr
    intro y hy
    rw [DFinsupp.sub_apply, hc y hy, sub_self]
  obtain ⟨a, ha⟩ := hr
  exact (classesLocalMap_mem_interiorCycle_range hd e I b).mpr
    ⟨a, c, by rw [ha, sub_sub_cancel]⟩

include hd in
theorem mem_interiorCycle_ker_iff (a : ZeroCycle U.toScheme) :
    a ∈ (interiorCycle e I).ker ↔
      ∃ c : ⨁ p : PointOne X, PointH F p.val n,
        (∀ y : closedPoints X, y.val ∉ U → δ c y = 0) ∧
        ∀ x : closedPoints U.toScheme,
          interiorCoordinate e I x (δ c (U.ι.onClosedPoints x)) = a x := by
  rw [interiorCycle_ker hd]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun y hy => ?_, fun x => ?_⟩
    · rw [hc, interiorCycleLift_outside e I y hy]
    rw [hc, interiorCoordinate_lift]
  rintro ⟨c, hc, he⟩
  obtain ⟨b, hb⟩ := (mem_interiorCycleLift_range_iff e I (δ c)).mpr hc
  have h : b = a := by
    ext x
    rw [← interiorCoordinate_lift e I x b, hb, he]
  exact ⟨c, hb.symm.trans (congrArg (interiorCycleLift e I) h)⟩

end HigherDimensionalClassFieldTheory.KatoSaito
