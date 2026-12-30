/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDifferential
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDescent

/-! # Comparing the coniveau boundary and a local section after excision -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor

variable {n : ℕ}

local notation "𝓕" => absolute (symbolsFunctor (n + 1)) X

open Order

variable [IsLocallyNoetherian X] [IsNormal X] [IsIntegral U.left] [NoetherianSpace U.left]
    {y : U.left} [IsDiscreteValuationRing (U.left.presheaf.stalk y)]

theorem boundary_eq_iff_residue (hx : IsClosed ({y} : Set U.left))
    (s t : (𝓕).obj.obj (op (openTest U (awayPoint y)))) :
    supportSectionBoundary (𝓕) (openInclusion U (awayPoint y)) s =
        supportSectionBoundary (𝓕) (openInclusion U (awayPoint y)) t ↔
      stalkResidue y n (value U (generic_mem_awayPoint y) (n + 1) s) =
        stalkResidue y n (value U (generic_mem_awayPoint y) (n + 1) t) := by
  rw [← sub_eq_zero, ← map_sub, boundary_eq_zero_iff_residue U y hx, map_sub, map_sub,
    sub_eq_zero]

variable [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    (x : closedPoints X) {S : Finset (closedPoints X)}

local notation "η" => genericPoint X

/-- On a chart avoiding all the other punctures, agreement with a boundary can
be tested directly on residues. -/
theorem localDifferential_germ_eq_iff (c : Centre U x y)
    (he : ∀ z ∈ S, x ≠ z → ∀ t : U.left, U.hom t ≠ z.val)
    (h : η ∈ punctured S) (a : K Γ(X, punctured S) (n + 1))
    (s : (𝓕).obj.obj (op (openTest U (awayPoint y)))) :
    onFinite (𝓕) U c.outside 1 (localDifferential hd x n
      (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom (n + 1) a)) =
        supportSectionBoundary (𝓕) (openInclusion U (awayPoint y)) s ↔
    stalkResidue y n (pullField U (n + 1)
      (RingMilnor.map (X.presheaf.germ (punctured S) (η) h).hom (n + 1) a)) =
        stalkResidue y n (value U (generic_mem_awayPoint y) (n + 1) s) := by
  rw [onFinite_localDifferential_germ hd x c he h a, boundary_eq_iff_residue c.closed]
  have e := value_toOpen U (c.outside_support he) (generic_mem_awayPoint y) h
    (denseRange_of_etale (schemeMap U)) a
  rw [e]
  rfl

/-- Restriction of a rational field class can be compared to an arbitrary
local representative after removing any finite set of other punctures. -/
theorem localDifferential_eq_of_chart [IsDiscreteValuationRing (X.presheaf.stalk x.val)]
    (c : Centre U x y) (a : K X.functionField (n + 1)) (b : ClosedPointH (𝓕) x 1)
    (s : (𝓕).obj.obj (op (openTest U (awayPoint y))))
    (hb : onFinite (𝓕) U c.outside 1 b =
      supportSectionBoundary (𝓕) (openInclusion U (awayPoint y)) s)
    (he : stalkResidue y n (pullField U (n + 1) a) =
      stalkResidue y n (value U (generic_mem_awayPoint y) (n + 1) s)) :
    localDifferential hd x n a = b := by
  obtain ⟨T, ht, d, rfl⟩ := exists_finite_representative hd a
  obtain ⟨D, hy, hD⟩ := c.shrink T
  let V := openTest U D
  let f := openInclusion U D
  let z : V.left := ⟨y, hy⟩
  have : Nonempty V.left := ⟨z⟩
  have : IsIntegral V.left := isIntegral_of_isOpenImmersion D.ι
  have : NoetherianSpace V.left := D.ι.isOpenEmbedding.isInducing.noetherianSpace
  have c' : Centre V x z := c.restrict hy
  have := c'.dvr
  apply (c'.onFinite_bijective (𝓕) 1).injective
  exact ((localDifferential_germ_eq_iff hd x c' hD ht d _).mpr
    (centre_residue_pull (y := y) (z := z) f rfl (c.onOpens_le c' f) _ s he)).trans
      (c.pull_boundary c' f b s hb).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
