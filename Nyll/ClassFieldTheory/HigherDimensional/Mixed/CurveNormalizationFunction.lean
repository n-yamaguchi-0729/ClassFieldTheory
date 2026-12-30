/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLocalSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationIso

/-! # The rational function on an arbitrary finite normalization -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} [IsIntegral Y] {U : X.Opens}
    (c : PointOne X) (hu : c.val ∈ U) (I : Modulus U)
    (f : Y ⟶ (integralComponentAt c.val).subscheme) (hb : IsBirational f)

local notation "Z" => integralComponentAt c.val
local notation "j" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)

/-- A residue class of degree one as a rational function on the
chosen normalization of the prime divisor. -/
def normalizedCurveFunction :
    K (X.residueField c.val) 1 ≃+ Additive Y.functionFieldˣ :=
  let e := RingEquiv.ofBijective (f.denseFieldMap hb.isDominant.denseRange)
    (denseFieldMap_bijective_of_birational f _ hb)
  (curveFunction c.val).trans (Units.mapEquiv e.toMulEquiv).toAdditive

theorem normalizedCurveFunction_apply (a : K (X.residueField c.val) 1) :
    (normalizedCurveFunction c f hb a).toMul =
      Units.map (f.denseFieldMap hb.isDominant.denseRange).toMonoidHom
        (curveFunction c.val a).toMul := rfl

theorem normalizedCurveFunction_map (a : K (X.residueField c.val) 1) :
    unitsEquiv Y.functionField
      (RingMilnor.map (f.denseFieldMap hb.isDominant.denseRange) 1
        ((unitsEquiv _).symm (curveFunction c.val a))) =
      normalizedCurveFunction c f hb a := by
  let k := f.denseFieldMap hb.isDominant.denseRange
  let t := (unitsEquiv _).symm (curveFunction c.val a)
  have h := DFunLike.congr_fun (map_toUnits k) t
  change unitsEquiv _ (RingMilnor.map k 1 t) =
    (Units.map k.toMonoidHom).toAdditive (unitsEquiv _ t) at h
  unfold t at h
  rw [AddEquiv.apply_symm_apply] at h
  exact h

theorem normalizedCurveFunction_mem_principal_iff (a : K (X.residueField c.val) 1)
    (y : Y) :
    (normalizedCurveFunction c f hb a).toMul ∈
        DVR.principal Y.functionField ((I.val.comap (f ≫ (j))).stalkIdeal y) ↔
      RingMilnor.map (f.denseFieldMap hb.isDominant.denseRange) 1
        ((unitsEquiv _).symm (curveFunction c.val a)) ∈
          stalkCongruence ((I.val.comap (j)).comap f) y 1 := by
  rw [stalkCongruence, mem_fractionCongruence_one_iff, normalizedCurveFunction_map,
    Scheme.IdealSheafData.comap_comp]

theorem normalizedCurveFunction_mem_principal (a : K (X.residueField c.val) 1)
    (y : Y)
    (h : (curveFunction c.val a).toMul ∈ DVR.principal (Z).subscheme.functionField
      ((I.val.comap (j)).stalkIdeal (f y))) :
    (normalizedCurveFunction c f hb a).toMul ∈
        DVR.principal Y.functionField ((I.val.comap (f ≫ (j))).stalkIdeal y) := by
  rw [normalizedCurveFunction_mem_principal_iff]
  apply map_mem_stalkCongruence
  rw [stalkCongruence, mem_fractionCongruence_one_iff, AddEquiv.apply_symm_apply]
  exact h

include hu hb in
theorem normalizedCurve_generic_mem :
    (f ≫ (j)) (genericPoint Y) ∈ U := by
  have := hb.isDominant
  rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant,
    show (j) (genericPoint (Z).subscheme) = c.val from genericPointOf_integralComponentAt c.val]
  exact hu

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
