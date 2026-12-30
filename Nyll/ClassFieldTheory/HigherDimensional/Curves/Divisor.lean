/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.Principal
public import Nyll.AlgebraicCurves.Models.ZeroCycles.Order
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-! # Zero-cycles and the divisors of the original function field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Stacks.Chow
open AlgebraicCurve EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c]

/-- Place coordinates using the very same stalks as in the inertia comparison. -/
def divisorEquiv :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ZeroCycle X ≃+ Divisor k X.functionField :=
  Finsupp.domCongr (closedPointPlaceEquiv c)

/-- The divisor of a single closed point has coefficient one at its place. -/
theorem divisorEquiv_point (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    divisorEquiv c (ZeroCycle.point x) = Finsupp.single (closedPointPlace c x) 1 :=
  Finsupp.equivMapDomain_single (closedPointPlaceEquiv c) x 1

/-- The divisor of a rational function is computed by the original normalized orders. -/
theorem divisorEquiv_principal {f : X.functionField} (hf : f ≠ 0) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∀ v : Place k X.functionField, divisorEquiv c (ZeroCycle.principal c f) v = v.ord f := by
  intro base v
  have := LocallyOfFiniteType.isLocallyNoetherian c
  obtain ⟨x, rfl⟩ := (closedPointPlaceEquiv c).surjective v
  have hx : Order.coheight x.val = 1 := by
    rw [← relativeDimension_eq_sub_one_iff_coheight_eq_one (fieldChowSituation k) c
      (ZeroCycle.curve_dimension c) x.val, sub_self]
    exact relativeDimension_eq_zero_of_isClosed (fieldChowSituation k) (fun _ _ ↦ rfl)
      c x.val (mem_closedPoints_iff.mp x.property)
  rw [divisorEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply, ZeroCycle.principal_apply]
  exact ((closedPointPlace c x).ord_eq_scheme_ord hx (closedPointStalkValuationEquiv c x)
    (closedPointStalkValuationEquiv_toFunctionField c x) hf).symm

/-- Every principal divisor, written in closed-point coordinates, has zero class. -/
theorem classOf_eq_zero_of_principal (z : ZeroCycle X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    Divisor.IsPrincipal (divisorEquiv c z) → ChowZero.classOf c z = 0 := by
  rintro base ⟨f, hf, h⟩
  have he : z = ZeroCycle.principal c f := by
    apply (divisorEquiv c).injective
    exact Finsupp.ext fun v ↦ (h v).trans (divisorEquiv_principal c hf v).symm
  rw [he, ZeroCycle.classOf_principal c hf]

variable [Finite k]

omit [IsProper c] in
/-- Corresponding places and closed points have equal residue degree over the
given base, including the contribution of the full constant field. -/
theorem closedPointPlace_deg (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    (closedPointPlace c x).deg = c.residueDegree x.val := by
  intro base
  let v := closedPointPlace c x
  let e : X.residueField x.val ≃+* v.ResidueField :=
    IsLocalRing.ResidueField.mapEquiv (closedPointStalkValuationEquiv c x)
  have := c.finite_residueField_of_closed x
  have : Finite v.ResidueField := Finite.of_equiv _ e.toEquiv
  have : Module.Finite k v.ResidueField := Module.Finite.of_finite
  have hv : Nat.card v.ResidueField = Nat.card k ^ v.deg :=
    Module.natCard_eq_pow_finrank
  have he := Nat.card_congr
    (Scheme.Spec.residueFieldIsoOfField (c x.val)).commRingCatIsoToRingEquiv.toEquiv
  let := Fintype.ofFinite k
  have hk : 1 < Nat.card k := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply (Nat.pow_right_inj hk).mp
  rw [← hv, ← Nat.card_congr e.toEquiv, c.card_residueField_pow x.val, he]

/-- The divisor identification preserves the entire integer degree. -/
theorem degree_divisorEquiv (z : ZeroCycle X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    Divisor.degree (divisorEquiv c z) = ZeroCycle.degree c z := by
  intro base
  have h : Divisor.degree.comp (divisorEquiv c).toAddMonoidHom = ZeroCycle.degree c := by
    apply ZeroCycle.hom_ext
    intro x
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, divisorEquiv_point,
      Divisor.degree_single, one_mul, closedPointPlace_deg, ZeroCycle.degree_point]
  exact DFunLike.congr_fun h z

end HigherDimensionalClassFieldTheory.Curves
