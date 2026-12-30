/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCurveMoving
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenRelations
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOrder

/-! # A presentation by interior cycles with congruences at all omitted points -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

open MilnorSupport RingMilnor Order

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hd : height (genericPoint X) = 1)
    (hU : genericPoint X ∈ U) (I : Modulus U)

include hU in
theorem curveInteriorCycle_ker :
    (interiorCycle (curvePointDegree hd) I).ker = openPrincipalRelations U I.val := by
  ext a
  rw [AddMonoidHom.mem_ker, curveInteriorCycle_eq_zero_iff_principal hd hU,
    mem_openPrincipalRelations_iff]
  refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun x => ?_
  let := dvr_closedPoint hd (U.ι.onClosedPoints x)
  dsimp only
  rw [intEquiv_stalkResidue, AddEquiv.apply_symm_apply]
  exact eq_comm

variable [X.IsSeparated]

/-- On a normal curve the cohomological class group is the
interior divisor group modulo the congruent principal divisors. -/
def curveInteriorEquiv : (ZeroCycle U.toScheme ⧸ openPrincipalRelations U I.val) ≃+
    Classes I.val 1 :=
  QuotientAddGroup.liftEquiv _ (curveInteriorCycle_surjective hd hU I)
    (curveInteriorCycle_ker hd hU I).symm

theorem curveInteriorEquiv_mk (a : ZeroCycle U.toScheme) :
    curveInteriorEquiv hd hU I (QuotientAddGroup.mk a) =
      interiorCycle (curvePointDegree hd) I a := rfl

theorem curveInteriorEquiv_symm_cycle (a : ZeroCycle U.toScheme) :
    (curveInteriorEquiv hd hU I).symm (interiorCycle (curvePointDegree hd) I a) =
      QuotientAddGroup.mk a :=
  (curveInteriorEquiv hd hU I).symm_apply_apply (QuotientAddGroup.mk a)

end HigherDimensionalClassFieldTheory.KatoSaito
