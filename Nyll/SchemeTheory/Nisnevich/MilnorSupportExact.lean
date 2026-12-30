/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportChartComparison

/-! # Exactness of the component of the coniveau boundary at a closed point -/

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

variable [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    (x : closedPoints X)

theorem exists_centre_avoiding (S : Finset (closedPoints X)) :
    ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left)
      (z : P.left) (_ : Centre P x z), ∀ w ∈ S, x ≠ w → ∀ t : P.left, P.hom t ≠ w.val := by
  classical
  let D := punctured (S.erase x)
  have hx : x.val ∈ D := (closedPoint_mem_punctured _ x).mpr (Finset.notMem_erase x S)
  have : Nonempty D.toScheme := ⟨⟨x.val, hx⟩⟩
  let z : D.toScheme := ⟨x.val, hx⟩
  have hu : UniqueFieldLifts D.ι {x.val} :=
    uniqueFieldLifts_of_open D.ι (Set.singleton_subset_iff.mpr ⟨z, rfl⟩)
  have hI : IsIntegral D.toScheme := isIntegral_of_isOpenImmersion D.ι
  refine ⟨testObj D, hI,
    D.ι.isOpenEmbedding.isInducing.noetherianSpace, z, ⟨rfl, hu⟩, ?_⟩
  intro w hw he t
  exact ((mem_punctured _ _).mp t.property w
    (Finset.mem_erase.mpr ⟨he.symm, hw⟩)).symm

variable [IsLocallyNoetherian X] [IsNormal X]
    [IsDiscreteValuationRing (X.presheaf.stalk x.val)]

/-- The kernel of the point component is detected by the tame residue. -/
theorem localDifferential_eq_zero_iff (a : K X.functionField (n + 1)) :
    localDifferential hd x n a = 0 ↔ stalkResidue x.val n a = 0 := by
  obtain ⟨S, h, b, rfl⟩ := exists_finite_representative hd a
  obtain ⟨P, _, _, z, c, he⟩ := exists_centre_avoiding x S
  have := c.dvr
  obtain ⟨e, hr⟩ := c.exists_residue_equiv n
  let a := RingMilnor.map (X.presheaf.germ (punctured S) (genericPoint X) h).hom (n + 1) b
  have hc : onFinite (𝓕) P c.outside 1 (localDifferential hd x n a) = 0 ↔
      stalkResidue z n (pullField P (n + 1) a) = 0 := by
    simpa only [map_zero] using localDifferential_germ_eq_iff hd x c he h b 0
  rw [hr] at hc
  constructor
  · intro ha
    apply e.injective
    rw [map_zero]
    exact hc.mp ((congrArg _ ha).trans (map_zero _))
  · intro ha
    apply (c.onFinite_bijective (𝓕) 1).injective
    rw [map_zero]
    exact hc.mpr ((congrArg e ha).trans (map_zero _))

theorem localDifferential_ker (n : ℕ) :
    (localDifferential hd x n).ker = (stalkResidue x.val n).ker :=
  AddSubgroup.ext (localDifferential_eq_zero_iff hd x)

/-- Every closed-point class has a rational representative. Take a local
section on a pointed chart, descend its residue and lift it by a uniformizer. -/
theorem localDifferential_surjective (n : ℕ) : Function.Surjective (localDifferential hd x n) := by
  intro b
  obtain ⟨P, _, _, z, c, s, hs⟩ := exists_boundary_chart x b
  have := c.dvr
  obtain ⟨e, he⟩ := c.exists_residue_equiv n
  obtain ⟨a, ha⟩ := stalkResidue_surjective x.val n
    (e.symm (stalkResidue z n (value P (generic_mem_awayPoint z) (n + 1) s)))
  refine ⟨a, localDifferential_eq_of_chart hd x c a b s hs ?_⟩
  rw [he, ha, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
