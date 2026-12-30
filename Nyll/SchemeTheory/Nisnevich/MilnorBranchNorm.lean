/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormStalk

/-! # Local norm characters on the branches of a finite cover

A character of the rational functions on a normal curve which vanishes
on principal units at a closed point induces one character for every
point above it. Their sum is the character of the global norm. At an
unramified point of residue degree one this individual character
recovers the original character under pullback.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

variable [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f)
    (x : closedPoints X) (I : X.IdealSheafData)

local notation "B" => {y : closedPoints Y // f y.val = x.val}
local notation "g" => Units.map (RingHom.toMonoidHom (f.denseFieldMap hf))

include hdX hdY in
theorem exists_fiber_norm_characters (hi : genericPoint X ∉ I.support)
    (hx : x.val ∈ I.support) {C : Type v} [AddCommGroup C]
    (χ : Additive X.functionFieldˣ →+ C)
    (hχ : ∀ a : X.functionFieldˣ, a ∈ DVR.principal X.functionField (I.stalkIdeal x.val) →
      χ (ofMul a) = 0) :
    ∃ ψ : (B) → Additive Y.functionFieldˣ →+ C,
      (∀ y (b : Y.functionFieldˣ), b ∈ DVR.principal Y.functionField
          ((I.comap f).stalkIdeal y.val.val) → ψ y (ofMul b) = 0) ∧
      (∀ b : Y.functionFieldˣ, (∑ᶠ y, ψ y (ofMul b)) = χ (ofMul (denseFieldNorm f hf b))) ∧
      ∀ y : (B), (maximalIdeal (X.presheaf.stalk (f y.val.val))).map
          (f.stalkMap y.val.val).hom = maximalIdeal (Y.presheaf.stalk y.val.val) →
        Function.Surjective (ResidueField.map (f.stalkMap y.val.val).hom) →
          ∀ a : X.functionFieldˣ, ψ y (ofMul (g a)) = χ (ofMul a) := by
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
  let E := fiberClosedEquiv hdX hdY f hf x
  have : IsDiscreteValuationRing R := dvr_closedPoint hdX x
  have (p : MaximalSpectrum S) : IsDiscreteValuationRing (A p) :=
    dvr_closedPoint hdY (E p).val
  let _ : ∀ p, Algebra R (A p) := fun p =>
    (fiberStalkMap f (e.symm p).val (e.symm p).property).toAlgebra
  have (p : MaximalSpectrum S) : IsScalarTower R S (A p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have (p : MaximalSpectrum S) : IsLocalHom (algebraMap R (A p)) :=
    inferInstanceAs (IsLocalHom (fiberStalkMap f (e.symm p).val (e.symm p).property))
  have : IsDominant f := ⟨hf⟩
  obtain ⟨y, hy⟩ :=
    (surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range).surj x.val
  let := (branchEvaluation f y hy).toAlgebra
  have (p : MaximalSpectrum S) : IsScalarTower S (A p) Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => RingHom.congr_fun
      (branchEvaluation_eq f y hy (e.symm p).val (e.symm p).property) r
  obtain ⟨ψ, hm, hs, hr⟩ := BranchNorm.exists_norm_characters_of_finite
    (S := S) (R := R) (fun p => (A p : Type u)) X.functionField Y.functionField
    (f.denseFieldMap hf) (branchEvaluation_injective f y hy) (branchEvaluation_algebraMap f y hy hf)
    (I.stalkIdeal x.val) (stalkIdeal_ne_bot_of_generic I hi x.val)
    (stalkIdeal_ne_top_of_mem I x.val hx) χ hχ
  refine ⟨fun z => ψ (E.symm z), ?_, ?_, ?_⟩
  · intro z
    obtain ⟨p, rfl⟩ := E.surjective z
    intro b hb
    simp only [E.symm_apply_apply]
    apply hm
    rwa [← stalkIdeal_fiberStalkMap f (E p).val.val (E p).property] at hb
  · intro b
    exact (finsum_comp_equiv E.symm (f := fun p => ψ p (ofMul b))).trans (hs b)
  · intro z
    obtain ⟨p, rfl⟩ := E.surjective z
    intro hm' hs' a
    simp only [E.symm_apply_apply]
    obtain ⟨m, s⟩ := fiberStalkMap_pointed f (E p).val.val (E p).property hm' hs'
    exact hr p m s a

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
