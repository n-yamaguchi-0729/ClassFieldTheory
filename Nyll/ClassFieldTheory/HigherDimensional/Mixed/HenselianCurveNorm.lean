/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FinitePush
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNorm

/-! # Henselian coordinates under dominant morphisms of arithmetic curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

namespace CurveModel

variable {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]
    (m : CurveModel T) (n : CurveModel Y) (f : T ⟶ Y)

theorem push_mem_henselian [IsDominant f] [LocallyOfFiniteType f] [JacobsonSpace Y]
    (a : m.Group) (ha : a ∈ m.henselian) : m.push n f a ∈ n.henselian := by
  cases m with
  | vertical v c =>
    cases n with
    | vertical w d =>
      obtain rfl := vertical_base_unique v w c d f
      let h := vertical_commutes v c d f
      have he : (vertical v c).push (vertical v d) f = curvePush c d f h := by
        apply continuous_hom_ext _ (continuous_push _ _ _) (continuous_curvePush c d f h)
        intro x
        rw [push_cycles]
        exact (curvePush_cycles c d f h x).symm
      rw [he]
      exact curvePush_henselian c d f h ha
    | horizontal K j =>
      exfalso
      apply horizontal_base K j
      rw [← generic_base_eq f, vertical_base v c]
      exact v.property
  | horizontal L i =>
    cases n with
    | vertical v c =>
      exfalso
      apply horizontal_base L i
      rw [generic_base_eq f, vertical_base v c]
      exact v.property
    | horizontal K j =>
      obtain ⟨_, hf⟩ := Arithmetic.exists_algebra_of_model_map K L j i f
      let u := Arithmetic.push K L j i f hf
      have he : (horizontal L i).push (horizontal K j) f = u.toMonoidHom.toAdditive := by
        apply continuous_hom_ext _ (continuous_push _ _ _) u.continuous
        intro x
        rw [push_cycles]
        exact congrArg Additive.ofMul (Arithmetic.push_cycles K L j i f hf x).symm
      rw [he]
      exact Arithmetic.classNorm_mem_henselianClasses K L _ _
        (Arithmetic.maps_places K L j i f hf) _ ha

theorem finitePush_mem_henselian [IsFinite f] (a : m.henselian) :
    m.finitePush n f a ∈ n.henselian := by
  have := n.jacobson
  have := surjective_of_finite_curves f m.dimension n.dimension
  exact m.push_mem_henselian n f a a.property

/-- Restriction of the full finite pushforward, with its subspace topology. -/
def henselianPush [IsFinite f] : m.henselian →ₜ+ n.henselian where
  toAddMonoidHom := ((m.finitePush n f).comp m.henselian.subtype).codRestrict _
    (m.finitePush_mem_henselian n f)
  continuous_toFun :=
    ((m.continuous_finitePush n f).comp continuous_subtypeVal).subtype_mk _

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
