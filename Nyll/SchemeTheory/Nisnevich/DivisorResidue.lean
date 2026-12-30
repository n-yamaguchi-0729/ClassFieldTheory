/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorComparison

/-! # Local Milnor cohomology in codimension one

On a normal locally Noetherian integral scheme with Noetherian space,
the local group at any point with discrete valuation ring is the Milnor
group of its residue field in one lower degree. The identification
takes the geometric boundary to the tame residue. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} {U V : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {x : X}

local notation "η" => genericPoint X

variable [IsIntegral X] [NoetherianSpace X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]

open RingMilnor

variable {n : ℕ}

local notation "M" n:max => absolute (symbolsFunctor (n + 1)) X

variable [IsLocallyNoetherian X] [IsNormal X]

theorem codimOneMilnor_surjective (n : ℕ) : Function.Surjective (codimOneMilnor x n) := by
  intro a
  obtain ⟨U, h, b, rfl⟩ := exists_pointClass a
  obtain ⟨P, _, _, g, y, c, s, hs⟩ := exists_divisor_boundary h b
  have hx := c.over
  subst x
  have := dvr_of_etale (schemeMap P) y
  have he := map_bijective n _ (residue_bijective_of_unique (schemeMap P) rfl c.unique)
  obtain ⟨r, hr⟩ := he.surjective
    (stalkResidue y n (value P (generic_mem_awayPoint y) (n + 1) s))
  obtain ⟨t, ht⟩ := stalkResidue_surjective (schemeMap P y) n r
  refine ⟨t, codimOneMilnor_eq_of_test h c g b s hs t ?_⟩
  rw [pullField, stalkResidue_pullback, ht, hr]

/-- The residue-field description of local cohomology at a discrete valuation point. -/
def codimOneResidueEquiv (n : ℕ) :
    PointH (M n) x 1 ≃+ K (X.residueField x) n :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (codimOneMilnor x n)
    (codimOneMilnor_surjective x n)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (codimOneMilnor_ker x n)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (stalkResidue x n)
          (stalkResidue_surjective x n)))

theorem codimOneResidueEquiv_milnor (a : K X.functionField (n + 1)) :
    codimOneResidueEquiv x n (codimOneMilnor x n a) = stalkResidue x n a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (codimOneMilnor x n)
    (codimOneMilnor_surjective x n)
  let f := (QuotientAddGroup.quotientAddEquivOfEq (codimOneMilnor_ker x n)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (stalkResidue x n)
      (stalkResidue_surjective x n))
  exact congrArg f (e.symm_apply_apply (QuotientAddGroup.mk a))

theorem codimOneResidueEquiv_symm (a : K X.functionField (n + 1)) :
    (codimOneResidueEquiv x n).symm (stalkResidue x n a) = codimOneMilnor x n a :=
  (codimOneResidueEquiv x n).symm_apply_eq.mpr (codimOneResidueEquiv_milnor x a).symm

theorem codimOneResidueEquiv_section (h : x ∈ U)
    (s : (M n).obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneResidueEquiv x n (codimOneSection (M n) x h s) =
      stalkResidue x n (milnorGenericEquiv X (n + 1)
        (genericSection (M n) _ (punctured_generic_mem h) s)) := by
  rw [← codimOneMilnor_section x h, codimOneResidueEquiv_milnor]

end AlgebraicGeometry.Scheme.Nisnevich
