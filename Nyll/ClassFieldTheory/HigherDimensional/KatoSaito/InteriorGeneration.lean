/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCycle

/-! # Generation by interior points and the remaining boundary condition

Each closed summand over the open is in the image already before
quotienting by the coniveau differential. For the other points we
identify the precise condition on representatives in the closed sum.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

variable [JacobsonSpace X] {d : ℕ}
    (e : ∀ x : closedPoints U.toScheme, InteriorPointH x d ≃+ ℤ)

open Classical in
theorem interiorCycleLift_of_mem (I : Modulus U) (y : closedPoints X) (hy : y.val ∈ U)
    (a : PointH (relativeMilnor I.val d) y.val d) :
    DirectSum.of (fun z : closedPoints X => PointH (relativeMilnor I.val d) z.val d) y a ∈
      (interiorCycleLift e I).range := by
  let t : U.toScheme := ⟨y.val, hy⟩
  have ht : IsClosed ({t} : Set U.toScheme) := by
    have h := (mem_closedPoints_iff.mp y.property).preimage U.ι.continuous
    rw [show U.ι ⁻¹' {y.val} = {t} by
      ext b
      change b.val = t.val ↔ b = t
      exact ⟨fun hbt => Subtype.ext hbt, fun hbt => congrArg Subtype.val hbt⟩] at h
    exact h
  let x : closedPoints U.toScheme := ⟨t, ht⟩
  let b := interiorPointEquiv I x d a
  refine ⟨e x b • ZeroCycle.point x, ?_⟩
  rw [interiorCycleLift_smul]
  exact congrArg (DirectSum.of (fun z : closedPoints X => PointH (relativeMilnor I.val d) z.val d)
    (U.ι.onClosedPoints x)) ((interiorPointEquiv I x d).symm_apply_apply a)

variable [IsNoetherian X] {n : ℕ}
    (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (g : ∀ x : closedPoints U.toScheme, InteriorPointH x (n + 1) ≃+ ℤ)
    (I : Modulus U)

include hd in
theorem classesLocalMap_mem_interiorCycle_range
    (b : ⨁ y : closedPoints X, PointH (relativeMilnor I.val (n + 1)) y.val (n + 1)) :
    classesLocalMap I.val (n + 1) b ∈ (interiorCycle g I).range ↔
    ∃ a : ZeroCycle U.toScheme, b - interiorCycleLift g I a ∈
      (coniveauDifferential (relativeMilnor I.val (n + 1)) n).range := by
  rw [← classesLocalMap_ker I.val hd]
  simp only [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

open Classical in
include hd in
theorem interiorCycle_surjective_iff :
    Function.Surjective (interiorCycle g I) ↔
    ∀ y : closedPoints X, y.val ∉ U →
      ∀ b : PointH (relativeMilnor I.val (n + 1)) y.val (n + 1),
        ∃ a : ZeroCycle U.toScheme,
          DirectSum.of (fun z : closedPoints X => PointH (relativeMilnor I.val (n + 1)) z.val
            (n + 1)) y b - interiorCycleLift g I a ∈
          (coniveauDifferential (relativeMilnor I.val (n + 1)) n).range := by
  constructor
  · intro h y _ b
    exact (classesLocalMap_mem_interiorCycle_range hd g I _).mp (h _)
  intro h z
  obtain ⟨a, rfl⟩ := classesLocalMap_surjective I.val hd z
  change classesLocalMap I.val (n + 1) a ∈ (interiorCycle g I).range
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add a b ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  | of y b =>
    by_cases hy : y.val ∈ U
    · obtain ⟨a, ha⟩ := interiorCycleLift_of_mem g I y hy b
      exact ⟨a, congrArg (classesLocalMap I.val (n + 1)) ha⟩
    exact (classesLocalMap_mem_interiorCycle_range hd g I _).mpr (h y hy b)

end HigherDimensionalClassFieldTheory.KatoSaito
