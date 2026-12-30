/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperReciprocity

/-! # Separated Wiesend classes and Chow classes for a proper scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

variable (p : X ⟶ Spec (.of k)) [IsProper p]

theorem component_eq_bot_of_discrete (B : Type*) [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [DiscreteTopology B] :
    AddSubgroup.connectedComponentOfZero B = ⊥ :=
  SetLike.coe_injective (connectedComponent_eq_singleton (0 : B))

/-- The separated class corresponds to an ordinary Chow class for a proper scheme. -/
def properSeparatedEquiv : SeparatedClasses p ≃+ ChowZero p :=
  have := discrete_classes p
  (QuotientAddGroup.quotientAddEquivOfEq (component_eq_bot_of_discrete (Classes p))).trans
    (QuotientAddGroup.quotientBot.trans (properEquiv p))

@[simp]
theorem properSeparatedEquiv_mk (a : Classes p) :
    properSeparatedEquiv p (QuotientAddGroup.mk a) = properEquiv p a := rfl

@[simp]
theorem properSeparatedEquiv_symm_apply (a : ChowZero p) :
    (properSeparatedEquiv p).symm a = QuotientAddGroup.mk ((properEquiv p).symm a) :=
  (properSeparatedEquiv p).symm_apply_eq.mpr ((properEquiv p).apply_symm_apply a).symm

/-- The same comparison restricted to integral degree zero. -/
def properSeparatedDegreeZeroEquiv : DegreeZeroClasses p ≃+ (ChowZero.degree p).ker :=
  have := discrete_classes p
  (QuotientAddGroup.quotientAddEquivOfEq (component_eq_bot_of_discrete (degree p).ker)).trans
    (QuotientAddGroup.quotientBot.trans (properDegreeZeroEquiv p))

@[simp]
theorem properSeparatedDegreeZeroEquiv_mk (a : (degree p).ker) :
    properSeparatedDegreeZeroEquiv p (QuotientAddGroup.mk a) = properDegreeZeroEquiv p a := rfl

@[simp]
theorem properSeparatedDegreeZeroEquiv_symm_apply (a : (ChowZero.degree p).ker) :
    (properSeparatedDegreeZeroEquiv p).symm a =
      QuotientAddGroup.mk ((properDegreeZeroEquiv p).symm a) :=
  (properSeparatedDegreeZeroEquiv p).symm_apply_eq.mpr
    ((properDegreeZeroEquiv p).apply_symm_apply a).symm

@[simp]
theorem properSeparatedDegreeZeroEquiv_degreeZeroClass (d : ZeroCycle X)
    (hd : ZeroCycle.degree p d = 0) :
    (properSeparatedDegreeZeroEquiv p (degreeZeroClass p d hd)).val = ChowZero.classOf p d :=
  properEquiv_cycles p d

variable [IsIntegral X] [Smooth p] (z : Spec (.of Ω) ⟶ X)

/-- A geometric sequence with trivial component yields the quotient formulation as well. -/
theorem GeometricSequence.componentSequence {q : X ⟶ Spec (.of k)} [Smooth q]
    [IsSeparated q] [QuasiCompact q] {w : Spec (.of Ω) ⟶ X}
    (h : GeometricSequence q w) : ComponentSequence q w := by
  apply h.openCorrespondence.of_open_image ⊤
  intro g _
  obtain ⟨e, he⟩ := h.degreeZero
  exact ⟨e.symm g, Subtype.ext ((he _).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply g)))⟩

/-- The component sequence for every smooth proper integral variety over a finite field. -/
theorem properComponentSequence : ComponentSequence p z :=
  (proper_geometricSequence p z).componentSequence

end HigherDimensionalClassFieldTheory.Wiesend
