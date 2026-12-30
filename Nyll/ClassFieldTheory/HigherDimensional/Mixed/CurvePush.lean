/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalBase
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModelMap
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormCycles
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalTopology

/-! # The pushforward between full horizontal or vertical curve groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]

namespace CurveModel

variable (m : CurveModel T) (n : CurveModel Y) (f : T ⟶ Y)
    [IsDominant f] [LocallyOfFiniteType f] [JacobsonSpace Y]

instance : T2Space m.Group := by
  cases m with
  | vertical v c =>
    let z := T.genericExtensionMorphism (SeparableClosure T.functionField)
    have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
      (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
    exact T2Space.of_injective_continuous (injective_curveArtin c z) (continuous_curveArtin c z)
  | horizontal K j =>
    let S := Arithmetic.places K (Set.range j)
    have := IdeleGroup.principalSubgroup_isClosed (K := K)
    have : T2Space (IdeleClassGroup K) := by infer_instance
    have := (Arithmetic.isCompact_interiorUnitClasses K S).isClosed
    exact inferInstanceAs (T2Space (Arithmetic.Classes K S))

theorem continuous_hom_ext {A : Type*} [AddCommGroup A] [TopologicalSpace A] [T2Space A]
    {g h : m.Group →+ A} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ a, g (m.cycles a) = h (m.cycles a)) : g = h :=
  DFunLike.coe_injective (m.cycles_dense.equalizer hg hh (funext he))

/-- Dominant morphisms preserve the vertical prime or induce finite
extensions of the number fields. Neither case requires properness. -/
theorem exists_push :
    ∃ g : m.Group →+ n.Group, Continuous g ∧
      ∀ a, g (m.cycles a) = n.cycles (ZeroCycle.push f a) := by
  cases m with
  | vertical v c =>
    cases n with
    | vertical w d =>
      obtain rfl := vertical_base_unique v w c d f
      exact exists_curvePush c d f (vertical_commutes v c d f)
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
      exact ⟨(Arithmetic.push K L j i f hf).toMonoidHom.toAdditive,
        (Arithmetic.push K L j i f hf).continuous,
        fun a ↦ congrArg Additive.ofMul (Arithmetic.push_cycles K L j i f hf a)⟩

/-- Norm with the full boundary terms in either characteristic. -/
def push : m.Group →+ n.Group := (m.exists_push n f).choose

theorem continuous_push : Continuous (m.push n f) := (m.exists_push n f).choose_spec.1

theorem push_cycles (a : ZeroCycle T) :
    m.push n f (m.cycles a) = n.cycles (ZeroCycle.push f a) :=
  (m.exists_push n f).choose_spec.2 a

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
