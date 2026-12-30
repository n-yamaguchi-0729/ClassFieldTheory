/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointRestriction
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionInterior

/-! # Point cohomology of relative Milnor sheaves outside the modulus

The comparison in every cohomological degree is induced by the inclusion
of the relative Milnor sheaf into the absolute sheaf. This makes its
compatibility with relaxation of the modulus immediate. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} {I J : X.IdealSheafData} {x : X} {d n : ℕ}

theorem isIso_restrict_milnorInclusion (P : X.Etale) (I : X.IdealSheafData)
    (h : I.comap P.hom = ⊤) (d : ℕ) :
    IsIso ((restrictSheaf P).map (kernel.ι (reduce (symbolsFunctor d) I))) :=
  IsIso.of_isIso_fac_right (interiorMilnorIso_hom P d I h).symm

/-- Local cohomology outside the modulus, unchanged by forgetting the modulus. -/
def milnorPointInclusionEquiv (I : X.IdealSheafData) (x : X) (hx : x ∉ I.support) (d n : ℕ) :
    PointH (relative (symbolsFunctor d) I) x n ≃+ PointH (absolute (symbolsFunctor d) X) x n := by
  let V : X.Opens := I.support.compl
  have h : I.comap V.ι = ⊤ := by
    rw [← IdealSheafData.support_eq_bot_iff, IdealSheafData.support_comap]
    apply eq_bot_iff.mpr
    intro y hy
    exact (y.property hy).elim
  have : IsIso ((openRestriction V).map (kernel.ι (reduce (symbolsFunctor d) I))) :=
    isIso_restrict_milnorInclusion (testObj V) I h d
  exact AddEquiv.ofBijective _
    (pointMap_bijective_of_isIso_restrict V (kernel.ι (reduce (symbolsFunctor d) I)) hx n)

theorem milnorPointInclusionEquiv_apply (hx : x ∉ I.support)
    (a : PointH (relative (symbolsFunctor d) I) x n) :
    milnorPointInclusionEquiv I x hx d n a =
      pointMap (kernel.ι (reduce (symbolsFunctor d) I)) x n a := rfl

theorem milnorPointInclusionEquiv_relax (i : I ≤ J) (hx : x ∉ I.support) (hy : x ∉ J.support)
    (a : PointH (relative (symbolsFunctor d) I) x n) :
    milnorPointInclusionEquiv J x hy d n (pointMap (relax (symbolsFunctor d) i) x n a) =
      milnorPointInclusionEquiv I x hx d n a := by
  rw [milnorPointInclusionEquiv_apply, milnorPointInclusionEquiv_apply, ← pointMap_comp, relax_ι]

theorem pointMap_relax_milnorPointInclusionEquiv_symm (i : I ≤ J)
    (hx : x ∉ I.support) (hy : x ∉ J.support) (a : PointH (absolute (symbolsFunctor d) X) x n) :
    pointMap (relax (symbolsFunctor d) i) x n ((milnorPointInclusionEquiv I x hx d n).symm a) =
      (milnorPointInclusionEquiv J x hy d n).symm a := by
  apply (milnorPointInclusionEquiv J x hy d n).injective
  rw [milnorPointInclusionEquiv_relax i hx, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich
