/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalSingle

/-! # Isolating one unramified branch in a norm identity -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open DVR

theorem exists_single_curve_unit [IsIntegral X] [X.IsSeparated] [IsLocallyNoetherian X]
    [IsNormal X] (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) {ι : Type*} [Finite ι]
    (p : ι → closedPoints X) (hp : Function.Injective p) (i : ι) (a : X.functionFieldˣ) :
    ∃ b : X.functionFieldˣ, b / a ∈ principal X.functionField (I.stalkIdeal (p i).val) ∧
      ∀ j ≠ i, b ∈ principal X.functionField (I.stalkIdeal (p j).val) := by
  have (k : ι) : IsDiscreteValuationRing (X.presheaf.stalk (p k).val) :=
    dvr_closedPoint hd (p k)
  have h : Pairwise fun j k =>
      ¬ (fractionDVF (X.presheaf.stalk (p j).val) X.functionField).valuation.IsEquiv
        (fractionDVF (X.presheaf.stalk (p k).val) X.functionField).valuation := by
    intro j k he hv
    exact he (hp (Subtype.ext (eq_of_stalk_valuation_isEquiv (p j).val (p k).val hv)))
  obtain ⟨l, hl, ho⟩ := exists_single_lift (fun j => X.presheaf.stalk (p j).val) X.functionField
    h (fun j => I.stalkIdeal (p j).val) (fun _ => stalkIdeal_ne_bot_of_generic I hi _) i
  exact ⟨l a, hl a, ho a⟩

variable [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f)
    (x : closedPoints X) (I : X.IdealSheafData)

local notation "B" => {y : closedPoints Y // f y.val = x.val}
local notation "g" => Units.map (RingHom.toMonoidHom (f.denseFieldMap hf))

include hdX hdY in
theorem character_norm_at (hi : genericPoint X ∉ I.support) (hx : x.val ∈ I.support)
    {C : Type v} [AddCommGroup C] (χ : Additive X.functionFieldˣ →+ C)
    (hχ : ∀ a : X.functionFieldˣ, a ∈ principal X.functionField (I.stalkIdeal x.val) →
      χ (ofMul a) = 0)
    (y : closedPoints Y) (hy : f y.val = x.val)
    (hm : (maximalIdeal (X.presheaf.stalk (f y.val))).map (f.stalkMap y.val).hom =
      maximalIdeal (Y.presheaf.stalk y.val))
    (hs : Function.Surjective (ResidueField.map (f.stalkMap y.val).hom))
    (a : X.functionFieldˣ) (b : Y.functionFieldˣ)
    (hb : b / g a ∈ principal Y.functionField ((I.comap f).stalkIdeal y.val))
    (ho : ∀ z : closedPoints Y, f z.val = x.val → z ≠ y →
      b ∈ principal Y.functionField ((I.comap f).stalkIdeal z.val)) :
    χ (ofMul (denseFieldNorm f hf b)) = χ (ofMul a) := by
  obtain ⟨ψ, hψ, hsum, hr⟩ := exists_fiber_norm_characters hdX hdY f hf x I hi hx χ hχ
  let t : (B) := ⟨y, hy⟩
  have hz (u : (B)) (hu : u ≠ t) : ψ u (ofMul b) = 0 :=
    hψ u b (ho u.val u.property (fun h => hu (Subtype.ext h)))
  refine (hsum b).symm.trans ((finsum_eq_single _ t hz).trans ?_)
  refine Eq.trans ?_ (hr t hm hs a)
  rw [← sub_eq_zero, ← map_sub, ← ofMul_div]
  exact hψ t _ hb

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
