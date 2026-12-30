/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenCycle
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCycleRelations

/-! # Principal relations on a dense open

An omitted point outside the modulus still requires the function to
be an integral unit. The definition applies on singular curves too.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] open_cycle_jacobson

variable {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) (I : X.IdealSheafData)

/-- Rational Milnor classes congruent to one at all omitted points. -/
def openCongruences : AddSubgroup (K X.functionField 1) :=
  ⨅ x : {x : closedPoints X // x.val ∉ U}, stalkCongruence I x.val.val 1

theorem mem_openCongruences_iff (a : K X.functionField 1) :
    a ∈ openCongruences U I ↔ ∀ x : closedPoints X, x.val ∉ U →
      (unitsEquiv X.functionField a).toMul ∈
        DVR.principal X.functionField (I.stalkIdeal x.val) := by
  rw [openCongruences, AddSubgroup.mem_iInf]
  exact Subtype.forall.trans (forall_congr' fun _ => forall_congr' fun _ =>
    mem_fractionCongruence_one_iff _ _ _)

theorem boundaryDiagonal_ker_le_openCongruences (h : ∀ x : X, x ∉ U → x ∈ I.support) :
    (boundaryDiagonal I 0).ker ≤ openCongruences U I := by
  intro a ha
  apply AddSubgroup.mem_iInf.mpr
  exact fun x => (mem_boundaryDiagonal_ker_iff I 0 a).mp ha ⟨x.val, h _ x.property⟩

theorem openCongruences_mono {J : X.IdealSheafData} (h : J ≤ I) :
    openCongruences U J ≤ openCongruences U I :=
  iInf_mono fun x => fractionCongruence_mono X.functionField 1
    (IdealSheafData.stalkIdeal_mono h x.val.val)

variable [IsNoetherian X] [JacobsonSpace X]

/-- Principal relations on the chosen open, computed on the compactification. -/
def openPrincipalRelations : AddSubgroup (ZeroCycle U.toScheme) :=
  (openCongruences U I).map ((restrictCycle U).comp (milnorOrderCycle X))

theorem mem_openPrincipalRelations_iff (z : ZeroCycle U.toScheme) :
    z ∈ openPrincipalRelations U I ↔ ∃ a : X.functionFieldˣ,
      (∀ x : closedPoints X, x.val ∉ U →
        a ∈ DVR.principal X.functionField (I.stalkIdeal x.val)) ∧
      ∀ x : closedPoints U.toScheme, z x = X.ord a (U.ι.onClosedPoints x).val := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(unitsEquiv X.functionField a).toMul, (mem_openCongruences_iff U I a).mp ha,
      fun x => (milnorOrderCycle_apply X a (U.ι.onClosedPoints x))⟩
  rintro ⟨a, ha, hz⟩
  obtain ⟨t, ht⟩ := (unitsEquiv X.functionField).surjective (Additive.ofMul a)
  refine ⟨t, (mem_openCongruences_iff U I t).mpr ?_, Finsupp.ext fun x => ?_⟩
  · rw [ht]
    exact ha
  rw [AddMonoidHom.comp_apply, restrictCycle_apply, milnorOrderCycle_apply, ht]
  exact (hz x).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
