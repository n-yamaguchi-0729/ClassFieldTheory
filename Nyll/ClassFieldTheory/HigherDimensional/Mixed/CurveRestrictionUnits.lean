/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionCycle

/-! # Units on a singular closure give units on the completed curve

The ideal may be pulled back without changing the exponent in this
direction. At an omitted point outside its support the hypothesis
still requires the function to be a unit. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q] [LocallyOfFiniteType q]
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}
    (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

open Stacks.Chow Order Scheme.Nisnevich.MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

open RingMilnor Puncture

local notation "c" => curvePoint q C r
local notation "g" => curveProjection q C r
local notation "hg" => curveProjection_isBirational q C r
local notation "W" => Scheme.Hom.opensRange r.embedding

attribute [local instance] open_cycle_jacobson normalized_jacobson

local notation "Z" => integralComponentAt (Subtype.val (curvePoint q C r))
local notation "j" => Scheme.Hom.isoOpensRange r.embedding

theorem curveFunctionEquiv_mem_openCongruences (I : Modulus U)
    (b : K (X.residueField (c).val) 1)
    (h : ∀ z : closedPoints (Z).subscheme, (Z).subschemeι z.val ∉ U →
      (curveFunction (c).val b).toMul ∈ DVR.principal (Z).subscheme.functionField
        ((I.val.comap (Z).subschemeι).stalkIdeal z.val)) :
    curveFunctionEquiv q C r b ∈ openCongruences W (r.inducedModulus I).val := by
  rw [curveFunctionEquiv_map, ← curveProjection_inducedModulus q C r I,
    Scheme.IdealSheafData.comap_comp]
  apply AddSubgroup.mem_iInf.mpr
  intro y
  apply map_mem_stalkCongruence
  have hclosed : (g) y.val.val ∈ closedPoints (Z).subscheme := by
    apply mem_closedPoints_iff.mpr
    simpa only [Set.image_singleton] using
      (g).isClosedMap _ (mem_closedPoints_iff.mp y.val.property)
  have hnu : (Z).subschemeι ((g) y.val.val) ∉ U := by
    change ((g) ≫ (Z).subschemeι) y.val.val ∉ U
    rw [curveProjection_subschemeι]
    intro he
    exact y.property (r.preimage_open.le he)
  rw [stalkCongruence, mem_fractionCongruence_one_iff, AddEquiv.apply_symm_apply]
  exact h ⟨_, hclosed⟩ hnu

theorem cycleMap_ker_of_openCongruences (I : Modulus U) (a : K r.completion.functionField 1)
    (ha : a ∈ openCongruences W (r.inducedModulus I).val) :
    ZeroCycle.push (j).inv (restrictCycle W (milnorOrderCycle r.completion a)) ∈
      (r.cycleMap I).ker := by
  rw [cycleMap_ker_eq_openPrincipal]
  refine ⟨a, ha, ?_⟩
  rw [← AddMonoidHom.comp_apply (ZeroCycle.push (j).hom), ← ZeroCycle.push_comp]
  simp only [Iso.inv_hom_id, ZeroCycle.push_id, AddMonoidHom.id_apply, AddMonoidHom.comp_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
