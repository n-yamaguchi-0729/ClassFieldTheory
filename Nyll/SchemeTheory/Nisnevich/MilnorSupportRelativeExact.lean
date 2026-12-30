/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal

/-! # The exact sequence at a closed point in the modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (x : closedPoints X)

variable (hx : x.val ∈ I.support) {d : ℕ} (hn : 0 < d)

local notation "𝓖" => relative (symbolsFunctor d) I

include hx hd hi in
theorem Centre.exists_modulus_equiv {U : X.Etale} [IsIntegral U.left] {y : U.left}
    (c : Centre U x y) (d : ℕ) :
    ∃ m : (K X.functionField d ⧸ stalkCongruence I x.val d) ≃+
        (K U.left.functionField d ⧸ stalkCongruence (I.comap (schemeMap U)) y d),
      ∀ a, modulusSymbol (I.comap (schemeMap U)) y d (pullField U d a) =
        m (modulusSymbol I x.val d a) := by
  have := dvr_closedPoint hd x
  exact exists_modulusSymbol_equiv I hi (schemeMap U) x.val y c.over hx c.residue_bijective d

include hx hn in
theorem relativeLocalDifferential_eq_zero_iff (a : K X.functionField d) :
    relativeLocalDifferential hd I hi x d a = 0 ↔ modulusSymbol I x.val d a = 0 := by
  have := dvr_closedPoint hd x
  obtain ⟨S, h, b, t, ht, rfl⟩ := exists_finite_relative_representative hd I hi a
  obtain ⟨P, _, _, z, c, he⟩ := exists_centre_avoiding x S
  have := c.dvr
  obtain ⟨e, hr⟩ := c.exists_modulus_equiv hd I hi x hx d
  let a := RingMilnor.map (X.presheaf.germ (punctured S) (genericPoint X) h).hom d b
  have hc : onFinite (𝓖) P c.outside 1 (relativeLocalDifferential hd I hi x d a) = 0 ↔
      modulusSymbol (I.comap (schemeMap P)) z d (pullField P d a) = 0 := by
    simpa only [map_zero] using relativeLocalDifferential_germ_eq_iff hd I hi x hx hn c he
      h b t ht 0
  rw [hr] at hc
  constructor
  · intro ha
    apply e.injective
    rw [map_zero]
    exact hc.mp ((congrArg _ ha).trans (map_zero _))
  · intro ha
    apply (c.onFinite_bijective (𝓖) 1).injective
    rw [map_zero]
    exact hc.mpr ((congrArg e ha).trans (map_zero _))

include hx hn in
theorem relativeLocalDifferential_ker :
    (relativeLocalDifferential hd I hi x d).ker = stalkCongruence I x.val d :=
  AddSubgroup.ext fun a => (relativeLocalDifferential_eq_zero_iff hd I hi x hx hn a).trans
    (modulusSymbol_eq_zero_iff I x.val a)

include hx hn in
theorem relativeLocalDifferential_surjective :
    Function.Surjective (relativeLocalDifferential hd I hi x d) := by
  have := dvr_closedPoint hd x
  intro b
  obtain ⟨P, _, _, z, c, s, hs⟩ := exists_boundary_chart x b
  have := c.dvr
  obtain ⟨e, he⟩ := c.exists_modulus_equiv hd I hi x hx d
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (stalkCongruence I x.val d)
    (e.symm (modulusSymbol (I.comap (schemeMap P)) z d
      (relativeValue I P (generic_mem_awayPoint z) d s)))
  refine ⟨a, relativeLocalDifferential_eq_of_chart hd I hi x hx hn c a b s hs ?_⟩
  rw [he]
  exact e.eq_symm_apply.mp ha

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
