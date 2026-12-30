/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDiagonal
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Independence of the discrete valuations at distinct points

On a separated integral scheme the valuation of a discrete valuation
stalk determines its centre. No properness or ground field is needed.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]

/-- Two discrete valuation stalks inducing equivalent valuations on the
function field have the same centre on the separated scheme. -/
theorem eq_of_stalk_valuation_isEquiv (x y : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (X.presheaf.stalk y)]
    (h : (DVR.fractionDVF (X.presheaf.stalk x) X.functionField).valuation.IsEquiv
      (DVR.fractionDVF (X.presheaf.stalk y) X.functionField).valuation) : x = y := by
  let V := (DVR.fractionDVF (X.presheaf.stalk x) X.functionField).valuation.valuationSubring
  let W := (DVR.fractionDVF (X.presheaf.stalk y) X.functionField).valuation.valuationSubring
  have he : W.toSubring = V.toSubring := by
    ext a
    exact h.le_one_iff_le_one.symm
  let i := algebraMap V X.functionField
  let η := Spec.map (CommRingCat.ofHom i)
  have : IsDominant η := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap i)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr
    rw [(RingHom.injective_iff_ker_eq_bot i).mp Subtype.val_injective]
    exact bot_le
  have centre (z : X) (e : X.presheaf.stalk z ≃+* V)
      (he : ∀ a, i (e a) = algebraMap (X.presheaf.stalk z) X.functionField a) :
      ∃ f : Spec (.of V) ⟶ X, η ≫ f = X.fromSpecStalk (genericPoint X) ∧
        f (IsLocalRing.closedPoint V) = z := by
    refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk z, ?_, ?_⟩
    · have ht : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom i =
          X.presheaf.stalkSpecializes (genericPoint_specializes z) := by
        ext a
        exact he a
      unfold η
      rw [← Spec.map_comp_assoc, ht, SpecMap_stalkSpecializes_fromSpecStalk]
    · have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
      exact (congrArg (fun p => X.fromSpecStalk z p)
        (IsLocalRing.comap_closedPoint e.toRingHom)).trans (X.fromSpecStalk_closedPoint (x := z))
  let a : X.presheaf.stalk x ≃+* V := IsDiscreteValuationRing.equivValuationSubring
    (A := X.presheaf.stalk x) (K := X.functionField)
  let b : X.presheaf.stalk y ≃+* W := IsDiscreteValuationRing.equivValuationSubring
    (A := X.presheaf.stalk y) (K := X.functionField)
  obtain ⟨f, hf, hfx⟩ := centre x a (fun _ => rfl)
  obtain ⟨g, hg, hgy⟩ := centre y (b.trans (RingEquiv.subringCongr he)) (fun _ => rfl)
  have e : f = g := ext_of_isDominant η (hf.trans hg.symm)
  exact hfx.symm.trans ((congrArg (fun l : Spec (.of V) ⟶ X =>
    l (IsLocalRing.closedPoint V)) e).trans hgy)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
