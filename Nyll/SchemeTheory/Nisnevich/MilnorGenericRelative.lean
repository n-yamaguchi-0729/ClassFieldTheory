/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGenericTest
public import Nyll.SchemeTheory.Nisnevich.MilnorPointInterior

/-! # Generic Milnor classes for a modulus

On an integral scheme the generic summand of the coniveau complex is
the Milnor group of the function field for any modulus missing the
generic point. Congruence symbols map to their ordinary germs and
relaxation acts as the identity on this group. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    {I J : X.IdealSheafData} {d : ℕ}

local notation "η" => genericPoint X
local notation "F" => relative (symbolsFunctor d) I

/-- The generic summand for the relative Milnor sheaf. -/
def milnorGenericRelativeEquiv (I : X.IdealSheafData) (hi : η ∉ I.support) (d : ℕ) :
    PointH (relative (symbolsFunctor d) I) (η) 0 ≃+ K X.functionField d :=
  (milnorPointInclusionEquiv I (η) hi d 0).trans (milnorGenericEquiv X d)

theorem milnorGenericRelativeEquiv_apply (hi : η ∉ I.support) (a : PointH (F) (η) 0) :
    milnorGenericRelativeEquiv I hi d a =
      milnorGenericEquiv X d (pointMap (kernel.ι (reduce (symbolsFunctor d) I)) (η) 0 a) := rfl

theorem milnorGenericRelativeEquiv_relax (i : I ≤ J) (hi : η ∉ I.support) (hj : η ∉ J.support)
    (a : PointH (F) (η) 0) :
    milnorGenericRelativeEquiv J hj d (pointMap (relax (symbolsFunctor d) i) (η) 0 a) =
      milnorGenericRelativeEquiv I hi d a :=
  congrArg (milnorGenericEquiv X d) (milnorPointInclusionEquiv_relax i hi hj a)

theorem pointMap_relax_milnorGenericRelativeEquiv_symm (i : I ≤ J)
    (hi : η ∉ I.support) (hj : η ∉ J.support) (a : K X.functionField d) :
    pointMap (relax (symbolsFunctor d) i) (η) 0 ((milnorGenericRelativeEquiv I hi d).symm a) =
      (milnorGenericRelativeEquiv J hj d).symm a :=
  pointMap_relax_milnorPointInclusionEquiv_symm i hi hj ((milnorGenericEquiv X d).symm a)

theorem milnorGenericRelativeEquiv_section (hi : η ∉ I.support) (h : η ∈ U)
    (s : (F).obj.obj (op (testObj U))) (a : K Γ(X, U) d)
    (ha : ((kernel.ι (reduce (symbolsFunctor d) I)).hom.app (op (testObj U))) s =
      milnorOpenSection U d a) :
    milnorGenericRelativeEquiv I hi d (genericSection (F) U h s) =
      RingMilnor.map (X.presheaf.germ U (η) h).hom d a := by
  rw [milnorGenericRelativeEquiv_apply, genericSection_natural, ha, milnorGenericEquiv_section]

theorem milnorGenericRelativeEquiv_symm_germ (hi : η ∉ I.support) (hd : 0 < d) (h : η ∈ U)
    (a : K Γ(X, U) d) (ha : RingMilnor.map U.topIso.inv.hom d a ∈
      congruence (closedSectionIdeal I (testObj U)) d) :
    (milnorGenericRelativeEquiv I hi d).symm
      (RingMilnor.map (X.presheaf.germ U (η) h).hom d a) =
        genericSection (F) U h (milnorCongruenceClass I hd (testObj U)
          (RingMilnor.map U.topIso.inv.hom d a) ha) := by
  apply (milnorGenericRelativeEquiv I hi d).injective
  rw [AddEquiv.apply_symm_apply]
  exact (milnorGenericRelativeEquiv_section hi h _ a
    (milnorCongruenceClass_ι I hd (testObj U) _ ha)).symm

end AlgebraicGeometry.Scheme.Nisnevich
