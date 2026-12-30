/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Classes
public import Nyll.SchemeTheory.Nisnevich.Coniveau

/-! # Point generators and relations for the class group at a fixed ideal

We apply the coniveau presentation to the relative Milnor sheaf.
The generators here are still local cohomology classes, before any
identification of local terms with Milnor groups of fields. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Forget supports in the local groups at closed points of the compactification. -/
def classesLocalMap (d : ℕ) :
    (⨁ x : closedPoints X, PointH (relativeMilnor I d) x.val d) →+ Classes I d :=
  localToGlobal (relativeMilnor I d) d

variable [IsNoetherian X] {d n : ℕ}

theorem classesLocalMap_surjective (hd : topologicalKrullDim X ≤ d) :
    Function.Surjective (classesLocalMap I d) :=
  localToGlobal_surjective hd (relativeMilnor I d)

variable (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))

include hd in
theorem classesLocalMap_ker :
    (classesLocalMap I (n + 1)).ker = (coniveauDifferential (relativeMilnor I (n + 1)) n).range :=
  localToGlobal_ker hd (relativeMilnor I (n + 1))

include hd in
/-- Equation (15) of Kerz, *Ideles in higher dimension*, with
classical relative Milnor coefficients at modulus `I`. -/
def classesConiveauEquiv :
    ((⨁ x : closedPoints X, PointH (relativeMilnor I (n + 1)) x.val (n + 1)) ⧸
      (coniveauDifferential (relativeMilnor I (n + 1)) n).range) ≃+ Classes I (n + 1) :=
  coniveauEquiv hd (relativeMilnor I (n + 1))

theorem classesConiveauEquiv_mk
    (a : ⨁ x : closedPoints X, PointH (relativeMilnor I (n + 1)) x.val (n + 1)) :
    classesConiveauEquiv I hd (QuotientAddGroup.mk a) = classesLocalMap I (n + 1) a := rfl

theorem classesConiveauEquiv_symm_classesLocalMap
    (a : ⨁ x : closedPoints X, PointH (relativeMilnor I (n + 1)) x.val (n + 1)) :
    (classesConiveauEquiv I hd).symm (classesLocalMap I (n + 1) a) = QuotientAddGroup.mk a :=
  (classesConiveauEquiv I hd).symm_apply_apply (QuotientAddGroup.mk a)

end HigherDimensionalClassFieldTheory.KatoSaito
