/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativePoint

/-! # The point components of the relative Milnor differential

The kernel formula is uniform over all closed points. Outside the
modulus the stalk ideal is the unit ideal and its positive-degree
congruence group is the full integral Milnor group.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

theorem congruence_top (R : Type u) [CommRing R] {d : ℕ} (hd : 0 < d) :
    congruence (⊤ : Ideal R) d = ⊤ := by
  have h : QuotientAddGroup.mk' (congruence (⊤ : Ideal R) d) = 0 := by
    apply hom_ext
    intro a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact symbol_mem_congruence ⊤ a ⟨0, hd⟩ (Submodule.mem_top)
  exact top_unique fun a _ => (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun h a)

theorem fractionCongruence_top (R F : Type u) [CommRing R] [Field F] [Algebra R F]
    {d : ℕ} (hd : 0 < d) :
    fractionCongruence F (⊤ : Ideal R) d = (map (algebraMap R F) d).range := by
  rw [fractionCongruence, congruence_top R hd, AddSubgroup.map_top]

end AlgebraicGeometry.RingMilnor

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (x : closedPoints X)

variable {d : ℕ} (hn : 0 < d)

omit [IsNormal X] in
/-- The point component in the intrinsic local cohomology group. -/
def curveRelativeComponent (d : ℕ) :
    K X.functionField d →+ PointH (relative (symbolsFunctor d) I) x.val 1 :=
  (DFinsupp.evalAddMonoidHom (β := fun z : closedPoints X =>
    PointH (relative (symbolsFunctor d) I) z.val 1) x).comp
      (curveRelativeDifferential hd hi d)

omit [IsNormal X] in
theorem curveRelativeComponent_apply (a : K X.functionField d) :
    curveRelativeComponent hd I hi x d a = curveRelativeDifferential hd hi d a x := rfl

include hn in
theorem curveRelativeComponent_surjective :
    Function.Surjective (curveRelativeComponent hd I hi x d) := by
  intro a
  by_cases hx : x.val ∈ I.support
  · let e := relativePointEquiv hd I hi x hx hn
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective _ (e a)
    refine ⟨b, e.injective ?_⟩
    exact (relativePointEquiv_curveRelativeDifferential hd I hi x hx hn b).trans hb
  obtain _ | n := d
  · exact (Nat.lt_irrefl _ hn).elim
  have := dvr_closedPoint hd x
  let e := relativeInteriorEquiv hd I x hx n
  obtain ⟨b, hb⟩ := stalkResidue_surjective x.val n (e a)
  refine ⟨b, e.injective ?_⟩
  exact (relativeInteriorEquiv_curveRelativeDifferential hd I hi x hx n b).trans hb

include hn in
theorem curveRelativeComponent_ker :
    (curveRelativeComponent hd I hi x d).ker =
      fractionCongruence X.functionField (I.stalkIdeal x.val) d := by
  apply AddSubgroup.ext
  intro a
  rw [AddMonoidHom.mem_ker, curveRelativeComponent_apply]
  by_cases hx : x.val ∈ I.support
  · let e := relativePointEquiv hd I hi x hx hn
    rw [← map_eq_zero_iff e e.injective]
    exact (congrArg (fun z => z = 0)
      (relativePointEquiv_curveRelativeDifferential hd I hi x hx hn a)).to_iff.trans
        (QuotientAddGroup.eq_zero_iff _)
  obtain _ | n := d
  · exact (Nat.lt_irrefl _ hn).elim
  have := dvr_closedPoint hd x
  let e := relativeInteriorEquiv hd I x hx n
  rw [← map_eq_zero_iff e e.injective, show e = relativeInteriorEquiv hd I x hx n from rfl,
    relativeInteriorEquiv_curveRelativeDifferential, stalkResidue_eq_zero_iff,
    I.stalkIdeal_eq_top_of_notMem_support hx, fractionCongruence_top _ _ hn]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
