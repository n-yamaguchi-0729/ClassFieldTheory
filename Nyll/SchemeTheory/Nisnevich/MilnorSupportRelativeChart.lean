/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeCriterion
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeDifferential
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDescent

/-! # Comparing the relative boundary on a pointed Nisnevich chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support) (x : closedPoints X)
    {U : X.Etale} {S : Finset (closedPoints X)} {d : ℕ}

local notation "𝓖" => relative (symbolsFunctor d) I
local notation "η" => genericPoint X

variable [IsIntegral U.left] {y : U.left} [IsDiscreteValuationRing (U.left.presheaf.stalk y)]
    {V : X.Etale} [IsIntegral V.left] {z : V.left}
    [IsDiscreteValuationRing (V.left.presheaf.stalk z)]

local notation "q" P:max t:max => modulusSymbol (I.comap (schemeMap P)) t d
local notation "rval" P:max t:max => relativeValue I P (generic_mem_awayPoint t) d

omit [NoetherianSpace X] in
theorem centre_modulus_pull (f : V ⟶ U) (h : f.left z = y)
    (i : awayPoint z ≤ f.left ⁻¹ᵁ awayPoint y)
    (a : K X.functionField d) (s : (𝓖).obj.obj (op (openTest U (awayPoint y))))
    (he : (q U y) (pullField U d a) = (q U y) ((rval U y) s)) :
    (q V z) (pullField V d a) = (q V z) ((rval V z) ((𝓖).obj.map (onOpens f i).op s)) := by
  subst y
  rw [relativeValue_onOpens I U f i _ (generic_mem_awayPoint _), ← pullField_comp f]
  rw [← sub_eq_zero, ← map_sub, modulusSymbol_eq_zero_iff] at he
  rw [← sub_eq_zero, ← map_sub, ← map_sub, modulusSymbol_eq_zero_iff, ← comap_left I f]
  exact map_mem_stalkCongruence _ f.left (dense_left f) z _ he

variable [IsLocallyNoetherian X] [IsNormal X] [NoetherianSpace U.left]
    (hx : x.val ∈ I.support) (hn : 0 < d)

include hx hn in
theorem relativeLocalDifferential_germ_eq_iff (c : Centre U x y)
    (he : ∀ z ∈ S, x ≠ z → ∀ t : U.left, U.hom t ≠ z.val)
    (h : η ∈ punctured S) (a : K Γ(X, punctured S) d)
    (t : (𝓖).obj.obj (op (testObj (punctured S))))
    (ht : forgetCongruence I _ d t = milnorOpenSection (punctured S) d a)
    (s : (𝓖).obj.obj (op (openTest U (awayPoint y)))) :
    onFinite (𝓖) U c.outside 1 (relativeLocalDifferential hd I hi x d
      (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom d a)) =
        supportSectionBoundary (𝓖) (openInclusion U (awayPoint y)) s ↔
      (q U y) (pullField U d (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom d a)) =
        (q U y) ((rval U y) s) := by
  rw [onFinite_relativeLocalDifferential hd I hi x c he h a t ht,
    boundary_eq_iff_modulusSymbol I U y (c.mem_comap I hx) c.closed
      (generic_not_mem_comap I hi U) hn,
    relativeValue_toOpen I U (c.outside_support he) (generic_mem_awayPoint y) h t a ht]

include hx hn in
theorem relativeLocalDifferential_eq_of_chart
    [IsDiscreteValuationRing (X.presheaf.stalk x.val)] (c : Centre U x y)
    (a : K X.functionField d) (b : ClosedPointH (𝓖) x 1)
    (s : (𝓖).obj.obj (op (openTest U (awayPoint y))))
    (hb : onFinite (𝓖) U c.outside 1 b =
      supportSectionBoundary (𝓖) (openInclusion U (awayPoint y)) s)
    (he : (q U y) (pullField U d a) = (q U y) ((rval U y) s)) :
    relativeLocalDifferential hd I hi x d a = b := by
  obtain ⟨T, hT, r, t, ht, rfl⟩ := exists_finite_relative_representative hd I hi a
  obtain ⟨D, hy, hD⟩ := c.shrink T
  let W := openTest U D
  let f := openInclusion U D
  let w : W.left := ⟨y, hy⟩
  have : Nonempty W.left := ⟨w⟩
  have : IsIntegral W.left := isIntegral_of_isOpenImmersion D.ι
  have : NoetherianSpace W.left := D.ι.isOpenEmbedding.isInducing.noetherianSpace
  have c' : Centre W x w := c.restrict hy
  have := c'.dvr
  apply (c'.onFinite_bijective (𝓖) 1).injective
  exact ((relativeLocalDifferential_germ_eq_iff hd I hi x hx hn c' hD hT r t ht _).mpr
    (centre_modulus_pull I (y := y) (z := w) f rfl (c.onOpens_le c' f) _ s he)).trans
      (c.pull_boundary c' f b s hb).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
