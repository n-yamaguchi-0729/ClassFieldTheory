/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportClosedGerm
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldMap
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointedQuotient

/-! # Relative fraction symbols on pointed étale charts -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable {Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (I : X.IdealSheafData)

/-- The image of the stalk congruence subgroup in the function field. -/
def stalkCongruence (x : X) (d : ℕ) : AddSubgroup (K X.functionField d) :=
  fractionCongruence X.functionField (I.stalkIdeal x) d

/-- Local symbol modulo the relative integral subgroup. -/
def modulusSymbol (x : X) (d : ℕ) :
    K X.functionField d →+ (K X.functionField d ⧸ stalkCongruence I x d) :=
  QuotientAddGroup.mk' _

theorem modulusSymbol_eq_zero_iff (x : X) {d : ℕ} (a : K X.functionField d) :
    modulusSymbol I x d a = 0 ↔ a ∈ stalkCongruence I x d :=
  QuotientAddGroup.eq_zero_iff _

theorem map_mem_stalkCongruence (f : Y ⟶ X) (hf : DenseRange f) (y : Y) {d : ℕ}
    (a : K X.functionField d) (ha : a ∈ stalkCongruence I (f y) d) :
    RingMilnor.map (f.denseFieldMap hf) d a ∈ stalkCongruence (I.comap f) y d := by
  rw [stalkCongruence, IdealSheafData.stalkIdeal_comap]
  exact map_fractionCongruence_le (f.stalkMap y).hom (f.denseFieldMap hf)
    (f.functionFieldMap_algebraMap_stalk hf y) _ d ⟨a, ha, rfl⟩

variable (hi : genericPoint X ∉ I.support)

include hi in
theorem exists_modulusSymbol_equiv (f : Y ⟶ X) [Etale f] (x : X) (y : Y)
    (e : f y = x) (hx : x ∈ I.support) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (hb : Function.Bijective (f.residueFieldMap y).hom) (d : ℕ) :
    ∃ m : (K X.functionField d ⧸ stalkCongruence I x d) ≃+
        (K Y.functionField d ⧸ stalkCongruence (I.comap f) y d),
      ∀ a, modulusSymbol (I.comap f) y d
        (RingMilnor.map (f.denseFieldMap (denseRange_of_etale f)) d a) =
          m (modulusSymbol I x d a) := by
  subst x
  have := dvr_of_etale f y
  let g := f.denseFieldMap (denseRange_of_etale f)
  have hc := f.functionFieldMap_algebraMap_stalk (denseRange_of_etale f) y
  have h : fractionCongruence Y.functionField
      ((I.stalkIdeal (f y)).map (f.stalkMap y).hom) d = stalkCongruence (I.comap f) y d := by
    rw [stalkCongruence, IdealSheafData.stalkIdeal_comap]
  let m := DVR.fractionCongruenceEquiv (f.stalkMap y).hom g (I.stalkIdeal (f y)) hc
    (map_maximalIdeal_of_etale f y) hb.surjective (stalkIdeal_ne_bot_of_generic I hi _)
      (stalkIdeal_ne_top_of_mem I _ hx) d
  exact ⟨m.trans (QuotientAddGroup.quotientAddEquivOfEq h), fun _ => rfl⟩

variable {U V : X.Etale}

omit [IsIntegral X] in
theorem comap_left (f : V ⟶ U) :
    (I.comap (schemeMap U)).comap f.left = I.comap (schemeMap V) := by
  rw [← IdealSheafData.comap_comp]
  exact congrArg I.comap (MorphismProperty.Over.w f)

include hi in
theorem generic_not_mem_comap (U : X.Etale) [IsIntegral U.left] :
    genericPoint U.left ∉ (I.comap (schemeMap U)).support := by
  rw [IdealSheafData.support_comap]
  change schemeMap U (genericPoint U.left) ∉ I.support
  rw [(schemeMap U).map_genericPoint_of_denseRange (denseRange_of_etale _)]
  exact hi

omit [IsIntegral X] in
theorem Centre.mem_comap {x : closedPoints X} {y : U.left} (c : Centre U x y)
    (hx : x.val ∈ I.support) : y ∈ (I.comap (schemeMap U)).support := by
  rw [IdealSheafData.support_comap]
  exact (show U.hom y ∈ I.support from c.over.symm ▸ hx)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
