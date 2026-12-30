/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurvePrincipal
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenRelations

/-! # Norms on degree-one Milnor classes with modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order RingMilnor

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f)

/-- The field norm in degree-one Milnor coordinates. -/
def milnorCurveNorm : K Y.functionField 1 →+ K X.functionField 1 :=
  (unitsEquiv _).symm.toAddMonoidHom.comp
    ((denseFieldNorm f hf).toAdditive.comp (unitsEquiv _).toAddMonoidHom)

omit [IsFinite f] in
theorem milnorCurveNorm_apply (a : K Y.functionField 1) :
    (unitsEquiv X.functionField (milnorCurveNorm f hf a)).toMul =
      denseFieldNorm f hf (unitsEquiv Y.functionField a).toMul :=
  congrArg Additive.toMul ((unitsEquiv X.functionField).apply_symm_apply _)

variable (U : X.Opens) (I : X.IdealSheafData)

include hdX hdY in
theorem milnorCurveNorm_mem_openCongruences [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] (a : K Y.functionField 1)
    (ha : a ∈ openCongruences (f ⁻¹ᵁ U) (I.comap f)) :
    milnorCurveNorm f hf a ∈ openCongruences U I := by
  rw [mem_openCongruences_iff] at ha ⊢
  intro x hx
  rw [milnorCurveNorm_apply]
  apply denseFieldNorm_mem_principal hdX hdY f hf
  intro y hy
  exact ha ⟨y, branch_closed hdX hdY f hf x y hy⟩
    (show f y ∉ U from fun h => hx (hy ▸ h))

variable [IsNoetherian X] [IsNoetherian Y] [JacobsonSpace X]

include hdX hdY in
theorem push_milnorOrderCycle_milnorCurveNorm (a : K Y.functionField 1) :
    ZeroCycle.push f (milnorOrderCycle Y a) = milnorOrderCycle X (milnorCurveNorm f hf a) := by
  have h := push_milnorOrderCycle_norm hdX hdY f hf (unitsEquiv Y.functionField a)
  rw [AddEquiv.symm_apply_apply] at h
  exact h

attribute [local instance] open_cycle_jacobson

include hdX hdY hf in
theorem push_openPrincipalRelations_le [JacobsonSpace Y] [IsNormal X] [IsNormal Y] :
    (openPrincipalRelations (f ⁻¹ᵁ U) (I.comap f)).map (ZeroCycle.push (f ∣_ U)) ≤
      openPrincipalRelations U I := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨milnorCurveNorm f hf a, milnorCurveNorm_mem_openCongruences hdX hdY f hf U I a ha, ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← restrictCycle_push,
    push_milnorOrderCycle_milnorCurveNorm hdX hdY f hf]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
