/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperCurveClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperRelations

/-! # The geometric Wiesend group of a proper scheme

The comparison with Chow zero-cycles uses the normalization of every
integral closed curve. There is no smoothness, projectivity or integrality
hypothesis on the proper scheme.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Stacks.Chow
open AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- No boundary factors remain in the quotient topology. -/
theorem discrete_classes : DiscreteTopology (Classes p) := by
  apply discreteTopology_of_isOpen_singleton_zero
  apply (isOpen_subgroup_iff p ⊥).mpr
  intro C
  have := discrete_curveClasses C.base
  exact isOpen_discrete _

theorem cycles_surjective : Function.Surjective (cycles p) :=
  have := discrete_classes p
  denseRange_discrete.mp (cycles_dense p)

/-- Every principal divisor on an integral closed curve, including a
singular one, vanishes in the ambient class group. -/
theorem cycles_push_principal (C : ClosedCurve p) {f : C.ideal.subscheme.functionField}
    (hf : f ≠ 0) :
    let := LocallyOfFiniteType.jacobsonSpace p
    cycles p (ZeroCycle.push C.ideal.subschemeι (ZeroCycle.principal C.structureMap f)) = 0 := by
  intro jac
  have := LocallyOfFiniteType.jacobsonSpace C.structureMap
  let g := dominantFunctionFieldMap C.normalize f
  have hg : g ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hf
  have he : ZeroCycle.push C.normalize (ZeroCycle.principal C.base g) =
      ZeroCycle.principal C.structureMap f :=
    ZeroCycle.push_principal_of_birational C.structureMap C.base C.normalize rfl
      C.isBirational_normalize f hf
  have hzero : curveCycles C.base (ZeroCycle.principal C.base g) = 0 := by
    apply (properCurveEquiv C.base).injective
    rw [properCurveEquiv_cycles, ZeroCycle.classOf_principal C.base hg, map_zero]
  have h := fromCurve_cycles p C (ZeroCycle.principal C.base g)
  change fromCurve p C (curveCycles C.base (ZeroCycle.principal C.base g)) =
    cycles p (ZeroCycle.push (C.normalize ≫ C.ideal.subschemeι) (ZeroCycle.principal C.base g)) at h
  rw [hzero, map_zero, ZeroCycle.push_comp, AddMonoidHom.comp_apply, he] at h
  exact h.symm

/-- The kernel of the cycle map is precisely rational equivalence. -/
theorem cycles_ker : (cycles p).ker = (ChowZero.classOf p).ker := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := QuasiCompact.compactSpace_of_compactSpace p
  apply le_antisymm
  · let _ : TopologicalSpace (ChowZero p) := ⊥
    have : DiscreteTopology (ChowZero p) := ⟨rfl⟩
    let g (C : ClosedCurve p) := (ChowZero.push C.base p C.inclusion C.inclusion_base).comp
      (properCurveEquiv C.base).toAddMonoidHom
    have hc (C : ClosedCurve p) : Continuous (g C) :=
      have := discrete_curveClasses C.base
      continuous_of_discreteTopology
    have he (C : ClosedCurve p) (x : closedPoints C.normalized) :
        g C (curvePoint C.base x) = ChowZero.classOf p (centre p C x) := by
      change ChowZero.push C.base p C.inclusion C.inclusion_base
        (properCurveEquiv C.base (curvePoint C.base x)) = _
      rw [← curveCycles_point, properCurveEquiv_cycles, ChowZero.push_classOf]
      rfl
    obtain ⟨φ, ⟨_, hφ, _⟩, _⟩ := existsUnique_lift p (ChowZero.classOf p) g hc he
    intro a ha
    rw [AddMonoidHom.mem_ker, ← hφ, AddMonoidHom.mem_ker.mp ha, map_zero]
  · have h (V : X.IdealSheafData) (hV : IsIntegral V.subscheme)
        (hd : schemeDeltaDimension (fieldChowSituation k) (V.subschemeι ≫ p) = ((1 : ℤ) : EInt))
        (g : (rationalFunctions V.subscheme)ˣ) :
        cycles p (ZeroCycle.ofCycle
          (principalDivisorPushforward (fieldChowSituation k) p V hV g)) = 0 := by
      have hc : IsCurve k (V.subschemeι ≫ p) := ZeroCycle.isCurve_of_dimension_one _ hd
      let C : ClosedCurve p := ⟨V, hc⟩
      let e := (rationalFunctionsEquivFunctionField V.subscheme).val
      have hne : e g.val ≠ 0 := (g.isUnit.map e).ne_zero
      rw [ZeroCycle.ofCycle_principalDivisorPushforward]
      exact cycles_push_principal p C (f := e g.val) hne
    let ψ := ZeroCycle.descend (fieldChowSituation k) p (cycles p) h
    intro a ha
    have he : ψ (ChowZero.classOf p a) = cycles p a :=
      ZeroCycle.descend_toChow (fieldChowSituation k) (fun _ _ ↦ rfl) p (cycles p) h a
    exact he.symm.trans ((congrArg ψ (AddMonoidHom.mem_ker.mp ha)).trans (map_zero ψ))

/-- The entire idèle class group identifies with the Chow group. -/
def properEquiv : Classes p ≃+ ChowZero p :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (cycles_surjective p)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (cycles_ker p)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (ChowZero.classOf_surjective p)))

@[simp]
theorem properEquiv_cycles (d : ZeroCycle X) :
    properEquiv p (cycles p d) = ChowZero.classOf p d := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (cycles_surjective p)
  change properEquiv p (e (QuotientAddGroup.mk d)) = _
  rw [properEquiv, AddEquiv.trans_apply, show
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (cycles_surjective p)).symm
      (e (QuotientAddGroup.mk d)) = QuotientAddGroup.mk d from e.symm_apply_apply _]
  rfl

theorem properEquiv_degree (a : Classes p) :
    ChowZero.degree p (properEquiv p a) = degree p a := by
  obtain ⟨d, rfl⟩ := cycles_surjective p a
  rw [properEquiv_cycles, ChowZero.degree_classOf, degree_cycles]

/-- The comparison preserves the actual reciprocity map. -/
theorem properEquiv_reciprocity [IsIntegral X] {L : Type u} [Field L] [IsSepClosed L]
    (z : Spec (.of L) ⟶ X) (a : Classes p) :
    HigherDimensionalClassFieldTheory.reciprocity p z (properEquiv p a) = reciprocity p z a := by
  obtain ⟨d, rfl⟩ := cycles_surjective p a
  rw [properEquiv_cycles, HigherDimensionalClassFieldTheory.reciprocity_classOf, reciprocity_cycles]

end HigherDimensionalClassFieldTheory.Wiesend
