/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.IncidentCurve
public import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumSpecialization
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

/-! # Incidence at possibly singular closed points -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open Stacks.Chow

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p]

/-- One can always find a curve through a closed point meeting the
specified open, allowing a residue extension on the normalization. -/
theorem exists_incident_branch (x : closedPoints X) (hx : x.val ≠ genericPoint X)
    (U : X.Opens) (hu : genericPoint X ∈ U) :
    ∃ (C : ClosedCurve p) (y : closedPoints C.normalized), C.inclusion y.val = x.val ∧
      C.inclusion (genericPoint _) ∈ U := by
  have := p.arithmetic_locallyNoetherian
  obtain ⟨z, hz, hi⟩ := exists_isImmediateSpecialization_mem_of_isLocallyClosed X
    U.isOpen.isLocallyClosed hu (genericPoint_specializes x.val) hx.symm
  let V := integralComponentAt z
  have : IsIntegral V.subscheme := isIntegral_integralComponentAt z
  have he : V.subschemeι (genericPoint V.subscheme) = z := genericPointOf_integralComponentAt z
  have hd : topologicalKrullDim V.subscheme = 1 :=
    arithmetic_dimension_one_of_immediate p V.subschemeι x (he.symm ▸ hi)
  let C : ClosedCurve p := ⟨V, inferInstance, hd, inferInstance⟩
  have hm : x.val ∈ Set.range V.subschemeι := by
    rw [V.range_subschemeι, coe_support_integralComponentAt]
    exact hi.1.mem_closure
  obtain ⟨t, ht⟩ := hm
  obtain ⟨u, hu'⟩ := C.normalize.surjective t
  have hx' : C.inclusion u = x.val := by
    rw [ClosedCurve.inclusion, Scheme.Hom.comp_apply, hu']
    exact ht
  have := C.base.arithmetic_jacobson
  obtain ⟨w, hw, hc⟩ := nonempty_inter_closedPoints (Z := C.inclusion ⁻¹' {x.val})
    ⟨u, hx'⟩ (x.property.preimage C.inclusion.continuous).isLocallyClosed
  refine ⟨C, ⟨w, hc⟩, hw, ?_⟩
  rw [ClosedCurve.inclusion, Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant C.normalize]
  exact he.symm ▸ hz

/-- A horizontal branch through any closed point on an integral scheme
dominant over the integers. -/
theorem exists_horizontal_branch [IsDominant p] (x : closedPoints X) :
    ∃ (C : ClosedCurve p) (y : closedPoints C.normalized), C.inclusion y.val = x.val ∧
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
  have := jacobsonSpace_spec_uliftInt.{u}
  have hc : IsClosed ({p x.val} : Set (Spec (.of (ULift.{u} ℤ)))) :=
    p.closedPoints_subset_preimage_closedPoints x.property
  have hn : p (genericPoint X) ≠ p x.val := by
    intro h
    exact p.arithmetic_generic_nonclosed (h.symm ▸ hc)
  let V : X.Opens := ⟨(p ⁻¹' {p x.val})ᶜ, (hc.preimage p.continuous).isOpen_compl⟩
  obtain ⟨C, y, hy, hV⟩ := exists_incident_branch p x
    (fun h => hn (congrArg p h.symm)) V hn
  refine ⟨C, y, hy, fun h => hV ?_⟩
  have hs := (genericPoint_specializes y.val).map C.base.continuous
  have hh : C.base y.val = C.base (genericPoint _) := hs.mem_closed h rfl
  exact hh.symm.trans (congrArg p hy)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
