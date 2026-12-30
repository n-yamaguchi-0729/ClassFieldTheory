/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularProjection

/-! # The rational presentation map at a singular curve point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsNoetherian X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (x : closedPoints X) {d : ℕ}

local notation "𝓖" => relative (symbolsFunctor d) I

theorem curveRelativeComponent_genericSection {D : X.Opens} (hx : x.val ∈ D)
    (h : genericPoint X ∈ D) (s : (𝓖).obj.obj (op (testObj D))) :
    curveRelativeComponent hd I hi x d
      (milnorGenericRelativeEquiv I hi d (genericSection (𝓖) D h s)) = 0 := by
  rw [curveRelativeComponent_apply, curveRelativeDifferential_apply, AddEquiv.symm_apply_apply]
  exact (congrArg (closedPointLocalEquiv (𝓖) x 1)
    (projection_pointBoundary_zero_of_section hd x hx h s)).trans (map_zero _)

theorem fractionCongruence_le_curveRelativeComponent_ker (d : ℕ) :
    fractionCongruence X.functionField (I.stalkIdeal x.val) d ≤
      (curveRelativeComponent hd I hi x d).ker := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨D, hD, b, s, hb, hs⟩ := exists_relativeOpen_germ I x.val a ha
  have h := (genericPoint_specializes x.val).mem_open D.isOpen hD
  rw [AddMonoidHom.mem_ker, ← hb, germ_comp_stalk x.val hD h,
    ← milnorGenericRelativeEquiv_section hi h s b hs]
  exact curveRelativeComponent_genericSection hd I hi x hD h s

/-- The comparison with the relative point group is defined without
any normality assumption on the curve or its normalization. -/
def singularPointMap (d : ℕ) :
    K X.functionField d ⧸ fractionCongruence X.functionField (I.stalkIdeal x.val) d →+
      PointH (relative (symbolsFunctor d) I) x.val 1 :=
  QuotientAddGroup.lift _ (curveRelativeComponent hd I hi x d)
    (fractionCongruence_le_curveRelativeComponent_ker hd I hi x d)

theorem singularPointMap_mk (a : K X.functionField d) :
    singularPointMap hd I hi x d (QuotientAddGroup.mk a) =
      curveRelativeDifferential hd hi d a x := rfl

theorem singularPointMap_bijective_of_normal [IsNormal X] (hn : 0 < d) :
    Function.Bijective (singularPointMap hd I hi x d) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a h
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [← curveRelativeComponent_ker hd I hi x hn]
    exact h
  intro b
  obtain ⟨a, ha⟩ := curveRelativeComponent_surjective hd I hi x hn b
  exact ⟨QuotientAddGroup.mk a, ha⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
