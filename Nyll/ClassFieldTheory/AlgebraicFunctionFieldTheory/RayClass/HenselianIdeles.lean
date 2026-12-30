/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorPoint
public import Mathlib.FieldTheory.SeparableClosure

/-! # Henselian boundary values for open curves

Inside a completion the henselization is the relative separable closure
of the function field. We restrict the components at the omitted places
only. The interior unit relation will remove the other local units. -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {I : Type*}
    (v : I → Place k K)

/-- The idèles with henselian components at every omitted place. -/
def henselianIdeles : Subgroup (IdeleGroup k K) where
  carrier := {a | ∀ w, w ∉ Set.range v →
    (a w : w.adicCompletion) ∈ separableClosure K w.adicCompletion}
  one_mem' _ _ := one_mem _
  mul_mem' {a b} ha hb w hw := mul_mem (ha w hw) (hb w hw)
  inv_mem' {a} ha w hw := by
    change ((a w)⁻¹ : w.adicCompletionˣ).val ∈ separableClosure K w.adicCompletion
    rw [Units.val_inv_eq_inv_val]
    exact inv_mem (ha w hw)

theorem interiorUnits_le_henselianIdeles : interiorUnits v ≤ henselianIdeles v := by
  intro a ha w hw
  rw [ha.2 w hw]
  exact one_mem _

theorem placeIdele_mem_henselianIdeles (i : I) (a : (v i).adicCompletionˣ) :
    IdeleGroup.placeIdele (v i) a ∈ henselianIdeles v := by
  intro w hw
  have he : w ≠ v i := fun h => hw ⟨i, h.symm⟩
  rw [← IdeleGroup.component_apply, IdeleGroup.component_placeIdele_of_ne _ _ _ he]
  exact one_mem _

variable [HasPrincipalDivisors k K]

theorem principalSubgroup_le_henselianIdeles :
    IdeleGroup.principalSubgroup k K ≤ henselianIdeles v := by
  rintro _ ⟨x, rfl⟩ w _
  exact (separableClosure K w.adicCompletion).algebraMap_mem (x : K)

/-- Projection to the full open-curve classes before restricting the boundary. -/
def openCurveIdele : IdeleGroup k K →ₜ* OpenCurveClasses v where
  toMonoidHom := (toOpenCurveClasses v).comp IdeleClassGroup.mk
  continuous_toFun := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk

theorem surjective_openCurveIdele : Function.Surjective (openCurveIdele v) :=
  (QuotientGroup.mk'_surjective _).comp IdeleClassGroup.mk_surjective

theorem isOpenMap_openCurveIdele : IsOpenMap (openCurveIdele v) :=
  QuotientGroup.isOpenMap_coe.comp QuotientGroup.isOpenMap_coe

theorem openCurveIdele_ker :
    (openCurveIdele v).toMonoidHom.ker = interiorUnits v ⊔ IdeleGroup.principalSubgroup k K := by
  change (toOpenCurveClasses v).ker.comap IdeleClassGroup.mk = _
  rw [toOpenCurveClasses, QuotientGroup.ker_mk', interiorUnitClasses, Subgroup.comap_map_eq,
    IdeleClassGroup.mk, QuotientGroup.ker_mk']

theorem openCurveIdele_ker_le :
    (openCurveIdele v).toMonoidHom.ker ≤ henselianIdeles v := by
  rw [openCurveIdele_ker]
  exact sup_le (interiorUnits_le_henselianIdeles v) (principalSubgroup_le_henselianIdeles v)

/-- Henselian classes as a subgroup of the full classes. -/
def henselianOpenCurveClasses : Subgroup (OpenCurveClasses v) :=
  (henselianIdeles v).map (openCurveIdele v).toMonoidHom

/-- Henselian boundary values are independent of the representative. -/
theorem openCurveIdele_mem_henselian_iff (a : IdeleGroup k K) :
    openCurveIdele v a ∈ henselianOpenCurveClasses v ↔ a ∈ henselianIdeles v := by
  change a ∈ ((henselianIdeles v).map (openCurveIdele v).toMonoidHom).comap
    (openCurveIdele v).toMonoidHom ↔ _
  rw [Subgroup.comap_map_eq_self (openCurveIdele_ker_le v)]

theorem openCurvePoint_mem_henselian (i : I) : openCurvePoint v i ∈ henselianOpenCurveClasses v :=
  ⟨_, placeIdele_mem_henselianIdeles v i (placeUniformizer (v i)), rfl⟩

end FunctionField.RayClass
