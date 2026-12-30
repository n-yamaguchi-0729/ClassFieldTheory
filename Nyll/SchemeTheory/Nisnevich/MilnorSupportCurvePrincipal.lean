/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveNorm
public import Nyll.SchemeTheory.Nisnevich.BranchNormFinite

/-! # The norm preserves all congruences on a normal curve -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order RingMilnor Stacks.Chow

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f) (x : closedPoints X)
    (I : X.IdealSheafData)

include hdX hdY in
theorem denseFieldNorm_mem_principal (a : Y.functionFieldˣ)
    (ha : ∀ y : Y, f y = x.val →
      a ∈ DVR.principal Y.functionField ((I.comap f).stalkIdeal y)) :
    denseFieldNorm f hf a ∈ DVR.principal X.functionField (I.stalkIdeal x.val) := by
  let R := X.presheaf.stalk x.val
  let S := f.pushforwardStalk x.val
  let e := f.fiberEquivMaximalSpectrum x.val
  let A (p : MaximalSpectrum S) := Y.presheaf.stalk (e.symm p).val
  have := f.moduleFinite_pushforwardStalk x.val
  let _ : ∀ p, Algebra S (A p) := fun p =>
    (f.stalkPushforwardOfEq (e.symm p).val (e.symm p).property).hom.toAlgebra
  have (p : MaximalSpectrum S) : IsLocalization.AtPrime (A p) p.asIdeal := by
    let q := e (e.symm p)
    have h : IsLocalization.AtPrime (A p) q.asIdeal :=
      f.isLocalization_stalk_of_fiber (e.symm p).val (e.symm p).property
    exact (show q = p from e.apply_symm_apply p) ▸ h
  let _ : ∀ p, Algebra R (A p) := fun p =>
    (fiberStalkMap f (e.symm p).val (e.symm p).property).toAlgebra
  have (p : MaximalSpectrum S) : IsScalarTower R S (A p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsDominant f := ⟨hf⟩
  obtain ⟨y, hy⟩ :=
    (surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range).surj x.val
  let := (branchEvaluation f y hy).toAlgebra
  have (p : MaximalSpectrum S) : IsScalarTower S (A p) Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => RingHom.congr_fun
      (branchEvaluation_eq f y hy (e.symm p).val (e.symm p).property) r
  let g := f.denseFieldMap hf
  let := g.toAlgebra
  let := (g.comp (algebraMap R X.functionField)).toAlgebra
  have : IsScalarTower R X.functionField Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => (branchEvaluation_algebraMap f y hy hf r).symm
  have : IsDomain S := Function.Injective.isDomain _ (branchEvaluation_injective f y hy)
  have : IsDiscreteValuationRing R := dvr_closedPoint hdX x
  have (p : MaximalSpectrum S) : IsDiscreteValuationRing (A p) :=
    dvr_closedPoint hdY ⟨_, branch_closed hdX hdY f hf x (e.symm p).val (e.symm p).property⟩
  have : IsFractionRing S Y.functionField :=
    BranchNorm.fractionRing_of_factor (fun p => (A p : Type u)) Y.functionField (e ⟨y, hy⟩)
  have hinj : Function.Injective (algebraMap R S) := by
    intro r s h
    exact IsFractionRing.injective R X.functionField (g.injective
      ((branchEvaluation_algebraMap f y hy hf r).symm.trans
        ((congrArg (algebraMap S Y.functionField) h).trans
          (branchEvaluation_algebraMap f y hy hf s))))
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  apply BranchNorm.norm_mem_principal_of_all (S := S) X.functionField Y.functionField
    (fun p => (A p : Type u)) (I.stalkIdeal x.val)
  intro p
  have h := ha (e.symm p).val (e.symm p).property
  rwa [← stalkIdeal_fiberStalkMap f (e.symm p).val (e.symm p).property] at h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
