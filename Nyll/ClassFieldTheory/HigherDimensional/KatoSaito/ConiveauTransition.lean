/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Coniveau
public import Nyll.SchemeTheory.Nisnevich.ConiveauCoefficients

/-! # Modulus transitions on the coniveau presentation

Weakening a congruence condition acts term by term on local
cohomology. The induced map on cokernels agrees with the transition
on Kato–Saito groups. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) {d n : ℕ}

theorem transition_classesLocalMap
    (a : ⨁ x : closedPoints X, PointH (relativeMilnor I d) x.val d) :
    transition h d (classesLocalMap I d a) =
      classesLocalMap J d (localSumMap (relax (RingMilnor.symbolsFunctor d) h) d a) :=
  localToGlobal_natural (relax (RingMilnor.symbolsFunctor d) h) a

variable [IsNoetherian X] (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))

theorem transition_classesConiveauEquiv
    (a : (⨁ x : closedPoints X, PointH (relativeMilnor I (n + 1)) x.val (n + 1)) ⧸
      (coniveauDifferential (relativeMilnor I (n + 1)) n).range) :
    transition h (n + 1) (classesConiveauEquiv I hd a) =
      classesConiveauEquiv J hd
        (coniveauMap (relax (RingMilnor.symbolsFunctor (n + 1)) h) n a) :=
  coniveauEquiv_natural (relax (RingMilnor.symbolsFunctor (n + 1)) h) hd a

theorem classesConiveauEquiv_symm_transition (a : Classes I (n + 1)) :
    (classesConiveauEquiv J hd).symm (transition h (n + 1) a) =
      coniveauMap (relax (RingMilnor.symbolsFunctor (n + 1)) h) n
        ((classesConiveauEquiv I hd).symm a) :=
  (coniveauEquiv_symm_natural (relax (RingMilnor.symbolsFunctor (n + 1)) h) hd a).symm

end HigherDimensionalClassFieldTheory.KatoSaito
