/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorComparison

/-! # Local cohomology on a boundary divisor

At the generic point of a component of the modulus, the first local
cohomology of the relative Milnor sheaf is the rational symbol group
modulo the image of the congruence subgroup of the local ring. The
boundary on rational classes is the canonical quotient map. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support TopologicalSpace Order RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} {d : ℕ}
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "η" => genericPoint X
local notation "𝓖" n:max => relative (symbolsFunctor n) I

variable [NoetherianSpace X] [IsLocallyNoetherian X] [IsNormal X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (hx : x ∈ I.support) (hn : 0 < d)

open RingMilnor.DVR

/-- Relative residue at a discrete valuation point of the boundary. -/
def codimOneRelativeEquiv :
    PointH (𝓖 d) x 1 ≃+
      (K X.functionField d ⧸ fractionCongruence X.functionField (I.stalkIdeal x) d) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (codimOneRelative I hi x d)
    (codimOneRelative_surjective I hi x hx d)).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq (codimOneRelative_ker I hi x hx hn))

theorem codimOneRelativeEquiv_apply (a : K X.functionField d) :
    codimOneRelativeEquiv I hi x hx hn (codimOneRelative I hi x d a) =
      QuotientAddGroup.mk a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (codimOneRelative I hi x d)
    (codimOneRelative_surjective I hi x hx d)
  let f := QuotientAddGroup.quotientAddEquivOfEq (codimOneRelative_ker I hi x hx hn)
  exact congrArg f (e.symm_apply_apply (QuotientAddGroup.mk a))

theorem codimOneRelativeEquiv_symm_mk (a : K X.functionField d) :
    (codimOneRelativeEquiv I hi x hx hn).symm (QuotientAddGroup.mk a) =
      codimOneRelative I hi x d a :=
  (codimOneRelativeEquiv I hi x hx hn).symm_apply_eq.mpr
    (codimOneRelativeEquiv_apply I hi x hx hn a).symm

theorem codimOneRelativeEquiv_boundary (a : PointH (𝓖 d) (η) 0) :
    codimOneRelativeEquiv I hi x hx hn (codimOneBoundary (𝓖 d) x a) =
      QuotientAddGroup.mk (milnorGenericRelativeEquiv I hi d a) := by
  rw [← codimOneRelativeEquiv_apply I hi x hx hn, codimOneRelative,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]

theorem codimOneRelativeEquiv_section (h : x ∈ U)
    (s : (𝓖 d).obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneRelativeEquiv I hi x hx hn (codimOneSection (𝓖 d) x h s) =
      QuotientAddGroup.mk (milnorGenericRelativeEquiv I hi d
        (genericSection (𝓖 d) _ (punctured_generic_mem h) s)) := by
  rw [← codimOneBoundary_section x h, codimOneRelativeEquiv_boundary]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
