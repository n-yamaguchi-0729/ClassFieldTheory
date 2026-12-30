/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportResidue

/-! # The degree-zero localization quotient and the tame residue -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : Spec (.of R) ⟶ X) [Etale p] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (n : ℕ)

local notation "G" => absolute (symbolsFunctor (n + 1)) X

theorem connecting_surjective :
    Function.Surjective (connecting (G) (puncture p F) 0) := by
  intro c
  obtain ⟨x, rfl⟩ := sectionBoundary_surjective p F n c
  exact ⟨(cohomologyZeroEquiv _ _).symm (affineClass (atFraction p F) (n + 1) x), rfl⟩

theorem connecting_ker :
    (connecting (G) (puncture p F) 0).ker = (res (G) (puncture p F) 0).range :=
  AddSubgroup.ext (connecting_eq_zero_iff _)

theorem forgetSupport_eq_zero (c : supported (puncture p F) (G) 1) :
    forgetSupport (G) (puncture p F) 1 c = 0 :=
  (forgetSupport_eq_zero_iff (puncture p F) (n := 0) c).mpr (connecting_surjective p F n c)

/-- The localization sequence gives the same quotient using actual sheaf cohomology. -/
def cohomologyQuotientEquiv :
    (cohomology (Etale.mk (atFraction p F)) (G) 0 ⧸ (res (G) (puncture p F) 0).range) ≃+
      supported (puncture p F) (G) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (connecting_ker p F n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (connecting (G) (puncture p F) 0)
      (connecting_surjective p F n))

theorem cohomologyQuotientEquiv_mk (a : cohomology (Etale.mk (atFraction p F)) (G) 0) :
    cohomologyQuotientEquiv p F n (QuotientAddGroup.mk a) =
      connecting (G) (puncture p F) 0 a := rfl

theorem residueEquiv_connecting (a : cohomology (Etale.mk (atFraction p F)) (G) 0) :
    residueEquiv p F n (connecting (G) (puncture p F) 0 a) =
      tameResidue R F n (fieldCohomologyEquiv (n + 1) (atFraction p F) a) := by
  rw [← residueEquiv_sectionBoundary p F n]
  congr 1
  let e := fieldCohomologyEquiv (n + 1) (atFraction p F)
  exact congrArg (connecting (G) (puncture p F) 0) (e.symm_apply_apply a).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
