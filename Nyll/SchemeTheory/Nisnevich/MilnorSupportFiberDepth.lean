/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchField
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOrderPush
public import Nyll.SchemeTheory.Nisnevich.MilnorPrincipalUnits

/-! # A common depth on the geometric branches of a singular curve point

Apply the conductor estimate to the finite direct image stalk.
Its maximal ideals are exactly the points of the fibre and their
localizations are the local rings of the normalization.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f) (hb : IsBirational f)
    (x : closedPoints X) (I : Ideal (X.presheaf.stalk x.val))
    (hI : I ≠ ⊥) (hp : I ≠ ⊤)

local notation "B" => {y : closedPoints Y // f y.val = x.val}
local notation "g" => Units.map (RingHom.toMonoidHom (f.denseFieldMap hf))

private theorem atPrime_of_eq {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (he : p = q)
    (h : IsLocalization p.primeCompl T) : IsLocalization.AtPrime T q := by
  subst q
  exact h

include hdX hdY hb hI hp in
theorem exists_fiber_symbol_depth (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (a : Fin d → X.functionFieldˣ) (i : Fin d),
      (∀ y : (B), g (a i) ∈ DVR.principal Y.functionField
        (maximalIdeal (Y.presheaf.stalk y.val.val) ^ N)) →
          symbol a ∈ fractionCongruence X.functionField I d := by
  let S := f.pushforwardStalk x.val
  let e := f.fiberEquivMaximalSpectrum x.val
  let A (p : MaximalSpectrum S) := Y.presheaf.stalk (e.symm p).val
  have := f.moduleFinite_pushforwardStalk x.val
  let _ : ∀ p, Algebra S (A p) := fun p =>
    (f.stalkPushforwardOfEq (e.symm p).val (e.symm p).property).hom.toAlgebra
  have (p : MaximalSpectrum S) : IsLocalization.AtPrime (A p) p.asIdeal :=
    atPrime_of_eq (congrArg MaximalSpectrum.asIdeal (e.apply_symm_apply p))
      (f.isLocalization_stalk_of_fiber (e.symm p).val (e.symm p).property)
  let b (p : MaximalSpectrum S) : (B) :=
    ⟨⟨(e.symm p).val, branch_closed hdX hdY f hf x _ (e.symm p).property⟩, (e.symm p).property⟩
  have (p : MaximalSpectrum S) : IsDiscreteValuationRing (A p) :=
    dvr_closedPoint hdY (b p).val
  have := hb.isDominant
  obtain ⟨y, hy⟩ :=
    (surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range).surj x.val
  let := (branchEvaluation f y hy).toAlgebra
  have (p : MaximalSpectrum S) : IsScalarTower S (A p) Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => RingHom.congr_fun
      (branchEvaluation_eq f y hy (e.symm p).val (e.symm p).property) r
  obtain ⟨N, hN, h⟩ := Modification.exists_common_symbol_depth_of_equiv S
    (fun p => (A p : Type u)) (f.denseFieldMap hf) (denseFieldMap_bijective_of_birational f hf hb)
    (branchEvaluation_injective f y hy) (branchEvaluation_algebraMap f y hy hf) I hI hp d
  exact ⟨N, hN, fun a i ha => h a i fun p => ha (b p)⟩

include hdX hdY hb hI hp in
theorem exists_fiber_principal_depth :
    ∃ N : ℕ, 0 < N ∧ ∀ a : X.functionFieldˣ,
      (∀ y : (B), g a ∈ DVR.principal Y.functionField
        (maximalIdeal (Y.presheaf.stalk y.val.val) ^ N)) →
          a ∈ DVR.principal X.functionField I := by
  obtain ⟨N, hN, h⟩ := exists_fiber_symbol_depth hdX hdY f hf hb x I hI hp 1
  refine ⟨N, hN, fun a ha => ?_⟩
  have hm := (mem_fractionCongruence_one_iff I X.functionField _).mp
    (h (fun _ => a) 0 ha)
  change (toUnits (symbol (fun _ : Fin 1 => a))).toMul ∈ _ at hm
  rw [toUnits_symbol] at hm
  exact hm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
