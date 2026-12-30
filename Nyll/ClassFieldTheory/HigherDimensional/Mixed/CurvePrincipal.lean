/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FinitePush
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RelativePrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ReducedRay
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnitMap
public import Nyll.SchemeTheory.Morphisms.IntegerRegular
public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat

/-! # Relative principal units on normalized arithmetic and geometric curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

/-- An arithmetic base curve, allowing any open number ring. -/
def HasNumberModel (R : Scheme.{u}) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (r : R ⟶ Spec (.of (𝓞 F))),
    IsOpenImmersion r

theorem hasNumberModel_integer : HasNumberModel (Spec (.of (ULift.{u} ℤ))) := by
  let S := Spec (.of (ULift.{u} ℤ))
  have := isNormal_of_isRegular S isRegular_spec_uliftInt
  exact Scheme.Hom.exists_horizontal_open (𝟙 S)
    (Scheme.Hom.arithmetic_dimension_le_one (𝟙 S)) (Scheme.Hom.arithmetic_generic_nonclosed _)

namespace CurveModel

variable {T Y R : Scheme.{u}} (m : CurveModel T) (g : T ⟶ R)

/-- Over an arithmetic base, the vertical tests use all missing
places and the horizontal ones use exactly the places with centre. -/
def principal : AddSubgroup m.Group := by
  cases m with
  | vertical v c => exact curveWild c
  | horizontal K j => exact (Arithmetic.relativeUnits K j g).toAddSubgroup

variable [IsIntegral T]

/-- At the absolute tame level the component and the principal units
together form an open subgroup of each curve class group. -/
theorem isOpen_principal_sup_component (p : T ⟶ Spec (.of (ULift.{u} ℤ))) :
    IsOpen ((m.principal p ⊔ AddSubgroup.connectedComponentOfZero m.Group :
      AddSubgroup m.Group) : Set m.Group) := by
  cases m with
  | vertical v c =>
    apply AddSubgroup.isOpen_mono le_sup_left
    exact isOpen_curveWild c
  | horizontal K j =>
    let U := Arithmetic.places K (Set.range j)
    let A := Arithmetic.Classes K U
    change IsOpen (((Arithmetic.relativeUnits K j p).toAddSubgroup ⊔
      AddSubgroup.connectedComponentOfZero (Additive A) : AddSubgroup (Additive A)) :
      Set (Additive A))
    rw [Arithmetic.relativeUnits_terminal]
    erw [← map_sup Subgroup.toAddSubgroup (Arithmetic.wildUnits K U)
      (Subgroup.connectedComponentOfOne A)]
    exact Arithmetic.isOpen_wildUnits_sup_component K U (Arithmetic.finite_missing_places K j)

variable [IsIntegral Y] (n : CurveModel Y) (f : T ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    [JacobsonSpace Y]

theorem principal_le_comap_push (hR : HasNumberModel R) (b : Y ⟶ R) :
    m.principal (f ≫ b) ≤ (n.principal b).comap (m.push n f) := by
  cases m with
  | vertical v c =>
    cases n with
    | vertical w d =>
      obtain rfl := vertical_base_unique v w c d f
      have h := vertical_commutes v c d f
      have he : (vertical v c).push (vertical v d) f = curvePush c d f h := by
        apply (vertical v c).continuous_hom_ext
          (continuous_push _ _ f) (continuous_curvePush c d f h)
        intro a
        rw [push_cycles]
        exact (curvePush_cycles c d f h a).symm
      rw [he]
      exact curveWild_le_comap_curvePush c d f h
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
      obtain ⟨F, _, _, r, _⟩ := hR
      obtain ⟨_, hf⟩ := Arithmetic.exists_algebra_of_model_map K L j i f
      have he : (horizontal L i).push (horizontal K j) f =
          (Arithmetic.push K L j i f hf).toMonoidHom.toAdditive := by
        apply (horizontal L i).continuous_hom_ext (continuous_push _ _ f)
          (Arithmetic.push K L j i f hf).continuous
        intro a
        rw [push_cycles]
        exact congrArg Additive.ofMul (Arithmetic.push_cycles K L j i f hf a).symm
      rw [he]
      exact Arithmetic.relativeUnits_le_comap_push K j b r L i f hf

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
