/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Boundary

/-! # Ordinary Chow groups as quotients of Wiesend groups over the integers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open Stacks.Chow
attribute [local instance] jacobsonSpace_spec_uliftInt

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The relation on a possibly singular curve is generated on its normalization. -/
theorem push_principal_mem_boundary (C : ClosedCurve p) {f : C.ideal.subscheme.functionField}
    (hf : f ≠ 0) :
    let := p.arithmetic_jacobson
    cycles p (ZeroCycle.push C.ideal.subschemeι
      (ZeroCycle.integerPrincipal (C.ideal.subschemeι ≫ p) C.dimension f)) ∈ boundary p := by
  intro jac
  have := (C.ideal.subschemeι ≫ p).arithmetic_jacobson
  let g := dominantFunctionFieldMap C.normalize f
  have hg : g ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hf
  let d := ZeroCycle.integerPrincipal C.base C.model.dimension g
  have he : ZeroCycle.push C.normalize d =
      ZeroCycle.integerPrincipal (C.ideal.subschemeι ≫ p) C.dimension f := by
    exact ZeroCycle.push_integerPrincipal_of_birational (C.ideal.subschemeι ≫ p)
      C.dimension C.normalize
      C.isBirational_normalize C.model.dimension f hf
  have hu := fromCurve_mem_boundary p C
    ((C.model.cycles_mem_boundary_iff C.base d).mpr ⟨g, hg, rfl⟩)
  rw [fromCurve_cycles] at hu
  change cycles p (ZeroCycle.push (C.normalize ≫ C.ideal.subschemeι) d) ∈ boundary p at hu
  rw [ZeroCycle.push_comp, AddMonoidHom.comp_apply, he] at hu
  exact hu

/-- Reduction of a cycle modulo the missing local factors. -/
def reducedCycles : ZeroCycle X →+ Classes p ⧸ boundary p :=
  (QuotientAddGroup.mk' (boundary p)).comp (cycles p)

/-- On any separated scheme of finite type over the integers, the full
boundary imposes exactly rational equivalence on zero-cycles. -/
theorem reducedCycles_ker : (reducedCycles p).ker = (IntegerChowZero.classOf p).ker := by
  have := p.arithmetic_jacobson
  have := QuasiCompact.compactSpace_of_compactSpace p
  apply le_antisymm
  · let _ : TopologicalSpace (IntegerChowZero p) := ⊥
    have : DiscreteTopology (IntegerChowZero p) := ⟨rfl⟩
    choose g hc hb he using fun C : ClosedCurve p => C.model.exists_lift_mod_boundary C.base
      ((IntegerChowZero.push C.base p C.inclusion rfl).comp (IntegerChowZero.classOf C.base))
      (by
        intro f hf
        rw [AddMonoidHom.comp_apply, ZeroCycle.integerClassOf_principal C.base _ hf, map_zero])
    have h (C : ClosedCurve p) (x : closedPoints C.normalized) :
        g C (branch p C x) = IntegerChowZero.classOf p (centre p C x) := by
      rw [branch, he, AddMonoidHom.comp_apply]
      exact IntegerChowZero.push_classOf C.base p C.inclusion rfl (ZeroCycle.point x)
    obtain ⟨φ, ⟨_, hφ, ht⟩, _⟩ := existsUnique_lift p (IntegerChowZero.classOf p) g hc h
    have hk : boundary p ≤ φ.ker := by
      refine iSup_le fun C => ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [AddMonoidHom.mem_ker, ht]
      exact hb C hx
    intro a ha
    rw [AddMonoidHom.mem_ker, ← hφ]
    exact hk ((QuotientAddGroup.eq_zero_iff _).mp ha)
  · have h (V : X.IdealSheafData) (hV : IsIntegral V.subscheme)
        (hd : schemeDeltaDimension integerChowSituation (V.subschemeι ≫ p) = ((1 : ℤ) : EInt))
        (g : (rationalFunctions V.subscheme)ˣ) :
        reducedCycles p (ZeroCycle.ofCycle
          (principalDivisorPushforward integerChowSituation p V hV g)) = 0 := by
      have hv : topologicalKrullDim V.subscheme = 1 :=
        (ZeroCycle.integer_delta_dimension_iff (V.subschemeι ≫ p) 1).mp hd
      let C : ClosedCurve p := ⟨V, hV, hv, inferInstance⟩
      let e := (rationalFunctionsEquivFunctionField V.subscheme).val
      have hne : e g.val ≠ 0 := (g.isUnit.map e).ne_zero
      rw [ZeroCycle.ofCycle_integerPrincipalPushforward p V hv g]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (push_principal_mem_boundary p C (f := e g.val) hne)
    let ψ := ZeroCycle.descend integerChowSituation p (reducedCycles p) h
    intro a ha
    have he : ψ (IntegerChowZero.classOf p a) = reducedCycles p a :=
      ZeroCycle.descend_toChow integerChowSituation integer_dimension_zero p (reducedCycles p) h a
    exact he.symm.trans ((congrArg ψ (AddMonoidHom.mem_ker.mp ha)).trans (map_zero ψ))

theorem cycles_mem_boundary_iff (d : ZeroCycle X) :
    cycles p d ∈ boundary p ↔ IntegerChowZero.classOf p d = 0 := by
  rw [← AddMonoidHom.mem_ker, ← reducedCycles_ker, AddMonoidHom.mem_ker]
  exact (QuotientAddGroup.eq_zero_iff _).symm

/-- The inverse can be computed on a cycle using only its closed points. -/
def chowEquiv : (Classes p ⧸ boundary p) ≃+ IntegerChowZero p :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (reducedCycles p)
    (cycles_mod_boundary_surjective p)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (reducedCycles_ker p)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (IntegerChowZero.classOf_surjective p)))

@[simp]
theorem chowEquiv_cycles (d : ZeroCycle X) :
    chowEquiv p (QuotientAddGroup.mk (cycles p d)) = IntegerChowZero.classOf p d := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (reducedCycles p)
    (cycles_mod_boundary_surjective p)
  change chowEquiv p (e (QuotientAddGroup.mk d)) = _
  rw [chowEquiv, AddEquiv.trans_apply, show
    (QuotientAddGroup.quotientKerEquivOfSurjective (reducedCycles p)
      (cycles_mod_boundary_surjective p)).symm (e (QuotientAddGroup.mk d)) =
        QuotientAddGroup.mk d from e.symm_apply_apply _]
  rfl

@[simp]
theorem chowEquiv_symm_classOf (d : ZeroCycle X) :
    (chowEquiv p).symm (IntegerChowZero.classOf p d) = QuotientAddGroup.mk (cycles p d) :=
  (chowEquiv p).symm_apply_eq.mpr (chowEquiv_cycles p d).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
