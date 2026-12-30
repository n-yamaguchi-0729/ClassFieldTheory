/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportLocalBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportHenselianValue

/-! # Relative Milnor support on a henselian local integral curve

The local point group is the quotient by the image of the congruence
group of the local ring, even when that ring is singular. The comparison
sends the localization boundary to the quotient map.
-/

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

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
    (e : Spec (.of R) ≅ X) (hn : 0 < d)

local notation "B" => punctured (Singleton.singleton x)

include e hn in
theorem curveRelativeComponent_ker_of_henselian :
    (curveRelativeComponent hd I hi x d).ker =
      fractionCongruence X.functionField (I.stalkIdeal x.val) d := by
  refine le_antisymm ?_ (fractionCongruence_le_curveRelativeComponent_ker hd I hi x d)
  intro a ha
  obtain ⟨p, rfl⟩ := (milnorGenericRelativeEquiv I hi d).surjective a
  obtain ⟨s, rfl⟩ := genericSection_punctured_surjective e hd x p
  rw [AddMonoidHom.mem_ker, curveRelativeComponent_punctured_section] at ha
  have hz := (closedPointLocalEquiv (𝓖) x 1).injective
    (ha.trans (map_zero (closedPointLocalEquiv (𝓖) x 1)).symm)
  obtain ⟨t, rfl⟩ := (relSectionBoundary_eq_zero_iff (le_top : (B) ≤ ⊤) s).mp hz
  erw [genericSection_res ((genericOne hd).mem_punctured {x}) le_top t]
  exact henselian_global_mem_stalkCongruence I e hi x.val hn t

include e hn in
theorem singularPointMap_bijective_of_henselian :
    Function.Bijective (singularPointMap hd I hi x d) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a h
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [← curveRelativeComponent_ker_of_henselian hd I hi x e hn]
    exact h
  intro b
  obtain ⟨a, ha⟩ := curveRelativeComponent_surjective_of_henselian hd I hi x e b
  exact ⟨QuotientAddGroup.mk a, ha⟩

/-- The quotient description, valid without any normality assumption. -/
def henselianCurvePointEquiv : PointH (𝓖) x.val 1 ≃+
    (K X.functionField d ⧸ fractionCongruence X.functionField (I.stalkIdeal x.val) d) :=
  (AddEquiv.ofBijective _ (singularPointMap_bijective_of_henselian hd I hi x e hn)).symm

theorem henselianCurvePointEquiv_differential (a : K X.functionField d) :
    henselianCurvePointEquiv hd I hi x e hn (curveRelativeDifferential hd hi d a x) =
      QuotientAddGroup.mk a :=
  (henselianCurvePointEquiv hd I hi x e hn).apply_symm_apply (QuotientAddGroup.mk a)

theorem henselianCurvePointEquiv_closedPointBoundary (a : OpenH (𝓖) (B) 0) :
    henselianCurvePointEquiv hd I hi x e hn (closedPointBoundary (𝓖) x 0 a) =
      QuotientAddGroup.mk (milnorGenericRelativeEquiv I hi d
        (genericSection (𝓖) (B) ((genericOne hd).mem_punctured _)
          (cohomologyZeroEquiv (testObj (B)) (𝓖) a))) := by
  rw [← curveRelativeComponent_closedPointBoundary hd I hi x a, curveRelativeComponent_apply]
  exact henselianCurvePointEquiv_differential hd I hi x e hn _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
