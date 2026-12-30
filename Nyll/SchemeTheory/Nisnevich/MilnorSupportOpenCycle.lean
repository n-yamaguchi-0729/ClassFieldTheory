/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCycle
public import Nyll.SchemeTheory.Cycles.Zero.Support

/-! # Restriction of zero-cycles to open subschemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace ZeroCycle

variable {X Y : Scheme.{u}} [JacobsonSpace X] (U : X.Opens)

theorem open_closedPoints_injective : Function.Injective U.ι.onClosedPoints := by
  intro x y h
  exact Subtype.ext (U.ι.isOpenEmbedding.injective (congrArg (fun x : closedPoints X => x.val) h))

/-- Forget coefficients at closed points outside the chosen open subscheme. -/
def restrictCycle : ZeroCycle X →+ ZeroCycle U.toScheme :=
  Finsupp.comapDomain.addMonoidHom (open_closedPoints_injective U)

theorem restrictCycle_apply (a : ZeroCycle X) (x : closedPoints U.toScheme) :
    restrictCycle U a x = a (U.ι.onClosedPoints x) := rfl

theorem restrictCycle_point (x : closedPoints U.toScheme) :
    restrictCycle U (point (U.ι.onClosedPoints x)) = point x :=
  Finsupp.comapDomain_single U.ι.onClosedPoints x (1 : ℤ) (open_closedPoints_injective U).injOn

theorem restrictCycle_point_outside (x : closedPoints X) (hx : x.val ∉ U) :
    restrictCycle U (point x) = 0 := by
  ext y
  have h : U.ι.onClosedPoints y ≠ x := by
    rintro rfl
    exact hx y.val.property
  exact Finsupp.single_eq_of_ne (a := x) h

theorem restrictCycle_push_ι (a : ZeroCycle U.toScheme) :
    restrictCycle U (push U.ι a) = a := by
  suffices h : (restrictCycle U).comp (push U.ι) = AddMonoidHom.id _ from
    DFunLike.congr_fun h a
  apply ZeroCycle.hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, push_point, Stacks.Chow.residueDegree_eq_one_of_isPreimmersion,
    one_smul, restrictCycle_point, AddMonoidHom.id_apply]

theorem exists_open_closedPoint (x : closedPoints X) (hx : x.val ∈ U) :
    ∃ y : closedPoints U.toScheme, U.ι.onClosedPoints y = x := by
  let y : U.toScheme := ⟨x.val, hx⟩
  have hy := (mem_closedPoints_iff.mp x.property).preimage U.ι.continuous
  have he : U.ι ⁻¹' {x.val} = {y} := by
    ext z
    change U.ι z = U.ι y ↔ z = y
    exact U.ι.isOpenEmbedding.injective.eq_iff
  rw [he] at hy
  exact ⟨⟨y, hy⟩, rfl⟩

variable [JacobsonSpace Y] (f : Y ⟶ X) [LocallyOfFiniteType f]

theorem open_cycle_jacobson : JacobsonSpace U.toScheme :=
  JacobsonSpace.of_isOpenEmbedding U.ι.isOpenEmbedding

attribute [local instance] open_cycle_jacobson

theorem restrictCycle_push (a : ZeroCycle Y) :
    restrictCycle U (push f a) = push (f ∣_ U) (restrictCycle (f ⁻¹ᵁ U) a) := by
  suffices h : (restrictCycle U).comp (push f) =
      (push (f ∣_ U)).comp (restrictCycle (f ⁻¹ᵁ U)) from DFunLike.congr_fun h a
  apply ZeroCycle.hom_ext
  intro y
  by_cases hy : y.val ∈ f ⁻¹ᵁ U
  · obtain ⟨z, rfl⟩ := exists_open_closedPoint (f ⁻¹ᵁ U) y hy
    have h : point ((f ⁻¹ᵁ U).ι.onClosedPoints z) = push (f ⁻¹ᵁ U).ι (point z) := by
      rw [push_point, Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h, restrictCycle_push_ι,
      ← AddMonoidHom.comp_apply (push f) (push (f ⁻¹ᵁ U).ι), ← push_comp]
    simp only [← morphismRestrict_ι f U, push_comp (f ∣_ U) U.ι,
      AddMonoidHom.comp_apply, restrictCycle_push_ι]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_point, map_nsmul,
    restrictCycle_point_outside U (f.onClosedPoints y) hy,
    restrictCycle_point_outside (f ⁻¹ᵁ U) y hy, smul_zero, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
