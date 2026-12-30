/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.Order
public import Nyll.AlgebraicCurves.Models.ZeroCycles.ClosedSubscheme
public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.AlgebraicCurves.Places.RingEquiv
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Zero-cycles in the coordinates of an arbitrary curve model -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Stacks.Chow

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k F : Type u} [Field k] [Field F] [Algebra k F] (M : CurveModel k F)

/-- A smooth proper integral curve model carries the scheme-theoretic curve structure. -/
theorem isCurve : IsCurve k M.toBase :=
  { toIsIntegral := inferInstance
    topologicalKrullDim_eq_one := by
      rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension M.toBase 1, Nat.cast_one] }

attribute [local instance] isCurve

/-- Divisor coordinates using the field specified by the model. -/
def zeroCycleEquivDivisor : ZeroCycle M.C ≃+ Divisor k F :=
  Finsupp.domCongr M.placeEquiv

/-- A point corresponds to the place singled out by the model. -/
theorem zeroCycleEquivDivisor_point (x : closedPoints M.C) :
    M.zeroCycleEquivDivisor (ZeroCycle.point x) = Finsupp.single (M.placeOfPoint x) 1 :=
  Finsupp.equivMapDomain_single M.placeEquiv x 1

/-- Scheme order at each closed point agrees with the order in the
specified function field, transported through the model's field isomorphism. -/
theorem principal_place_order (x : closedPoints M.C) {f : F} (hf : f ≠ 0) :
    ZeroCycle.principal M.toBase (M.ffEquiv f) x = (M.placeOfPoint x).ord f := by
  let _ : Algebra k M.C.functionField := (baseToFunctionField M.toBase).toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have hx : Order.coheight x.val = 1 := by
    rw [← relativeDimension_eq_sub_one_iff_coheight_eq_one (fieldChowSituation k) M.toBase
      (ZeroCycle.curve_dimension M.toBase) x.val, sub_self]
    exact relativeDimension_eq_zero_of_isClosed (fieldChowSituation k) (fun _ _ ↦ rfl)
      M.toBase x.val (mem_closedPoints_iff.mp x.property)
  let v := M.placeOfPoint x
  let e := M.ffEquiv
  have he : ∀ a : k, e (algebraMap k F a) = algebraMap k M.C.functionField a :=
    M.ffEquiv_algebraMap
  let t := (M.stalkValuationEquiv x).trans (Place.congrValuationSubringEquiv e he v)
  have ht (a : M.C.presheaf.stalk x.val) :
      (t a : M.C.functionField) = algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a :=
    e.apply_symm_apply _
  rw [ZeroCycle.principal_apply, ← Place.ord_congrRingEquiv e he]
  exact ((Place.congrRingEquiv e he v).ord_eq_scheme_ord hx t ht
    ((map_ne_zero_iff e e.injective).2 hf)).symm

/-- A principal divisor gives zero in the model's Chow group. -/
theorem classOf_zero_of_principal (a : ZeroCycle M.C)
    (ha : Divisor.IsPrincipal (M.zeroCycleEquivDivisor a)) :
    ChowZero.classOf M.toBase a = 0 := by
  obtain ⟨f, hf, h⟩ := ha
  have he : a = ZeroCycle.principal M.toBase (M.ffEquiv f) := by
    apply Finsupp.ext
    intro x
    rw [M.principal_place_order x hf]
    have hx := h (M.placeEquiv x)
    rw [zeroCycleEquivDivisor, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply] at hx
    exact hx
  rw [he]
  exact ZeroCycle.classOf_principal M.toBase ((map_ne_zero_iff M.ffEquiv M.ffEquiv.injective).2 hf)

end AlgebraicCurve.CurveModel
