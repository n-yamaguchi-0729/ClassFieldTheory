/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.ClosedSubscheme

/-! # The intrinsic Chow group of zero-cycles on a proper scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ChowZero
attribute [local instance] IsVariety.toIsIntegral


variable {k L : Type u} [Field k] [Field L] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : X ⟶ Spec (.of L))

/-- Taking the principal cycle on a curve is independent of the ground field. -/
theorem principal_eq [IsCurve k p] [IsCurve L q] (g : X.functionField) :
    ZeroCycle.principal p g = ZeroCycle.principal q g := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  exact Finsupp.ext fun x ↦ (ZeroCycle.principal_apply p g x).trans
    (ZeroCycle.principal_apply q g x).symm

variable [IsProper p] [IsProper q]

/-- Each generator of rational equivalence for the first structure map
is rationally equivalent to zero for the second. -/
theorem changeField_kills (V : X.IdealSheafData) (hV : IsIntegral V.subscheme)
    (h : schemeDeltaDimension (fieldChowSituation k) (V.subschemeι ≫ p) = ((1 : ℤ) : EInt))
    (g : (rationalFunctions V.subscheme)ˣ) :
    let := QuasiCompact.compactSpace_of_compactSpace p
    classOf q (ZeroCycle.ofCycle (principalDivisorPushforward
      (fieldChowSituation k) p V hV g)) = 0 := by
  intro compact
  have hp : IsCurve k (V.subschemeι ≫ p) := ZeroCycle.isCurve_of_dimension_one _ h
  have hq : IsCurve L (V.subschemeι ≫ q) :=
    { toIsIntegral := hV
      topologicalKrullDim_eq_one := hp.topologicalKrullDim_eq_one }
  have := LocallyOfFiniteType.jacobsonSpace p
  let e := (rationalFunctionsEquivFunctionField V.subscheme).val
  have hn : e g.val ≠ 0 := (g.isUnit.map e).ne_zero
  rw [ZeroCycle.ofCycle_principalDivisorPushforward,
    principal_eq (V.subschemeι ≫ p) (V.subschemeι ≫ q),
    ← push_classOf (V.subschemeι ≫ q) q V.subschemeι rfl,
    ZeroCycle.classOf_principal _ hn, map_zero]

/-- Change the finite-type structure map, keeping the scheme and the cycle.
No embedding between the two fields is required. -/
def changeField : ChowZero p →+ ChowZero q :=
  let := QuasiCompact.compactSpace_of_compactSpace p
  ZeroCycle.descend (fieldChowSituation k) p (classOf q) (changeField_kills p q)

/-- Every representative is unchanged. -/
@[simp]
theorem changeField_classOf (a : ZeroCycle X) :
    changeField p q (classOf p a) = classOf q a := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  exact ZeroCycle.descend_toChow (fieldChowSituation k) (fun _ _ ↦ rfl) p (classOf q)
    (changeField_kills p q) a

/-- The group is intrinsic, though its degree map depends on the field. -/
def changeFieldEquiv : ChowZero p ≃+ ChowZero q where
  toFun := changeField p q
  map_add' := map_add _
  invFun := changeField q p
  left_inv a := by
    obtain ⟨a, rfl⟩ := classOf_surjective p a
    rw [changeField_classOf, changeField_classOf]
  right_inv a := by
    obtain ⟨a, rfl⟩ := classOf_surjective q a
    rw [changeField_classOf, changeField_classOf]

end AlgebraicGeometry.ChowZero
