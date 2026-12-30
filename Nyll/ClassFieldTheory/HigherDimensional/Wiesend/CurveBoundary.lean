/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveDensity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnits
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.MissingPlaces

/-! # Principal cycles after removal of the full boundary on an open curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace Stacks.Chow
open EtaleFundamentalGroups.Inertia FunctionField FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

omit [Finite k] in
/-- Images of all the local factors on a smooth completion outside the open. -/
def curveBoundary : AddSubgroup (CurveClasses c) :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  (Subgroup.toAddSubgroup (G := OpenCurveClasses v)) (missingPlaceClasses v)

omit [Finite k] in
theorem isOpen_curveBoundary : IsOpen (curveBoundary c : Set (CurveClasses c)) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact isOpen_missingPlaceClasses v

omit [Finite k] in
theorem curveUnits_le_curveBoundary : curveUnits c ≤ curveBoundary c := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact Subgroup.toAddSubgroup.monotone (boundaryUnits_le_missingPlaceClasses v 0)

omit [Finite k] in
theorem curveBoundary_eq_bot [IsProper c] : curveBoundary c = ⊥ := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact congrArg Subgroup.toAddSubgroup
    (missingPlaceClasses_eq_bot v (closedPointPlace_surjective c))

omit [Finite k] in
private theorem exists_interior_idele (d : ZeroCycle X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∃ a : IdeleGroup k F, Additive.ofMul (toOpenCurveClasses v (IdeleClassGroup.mk a)) =
      curveCycles c d ∧ ∀ x, (IdeleGroup.divisor a).toAdd (v x) = d x := by
  intro base field
  let t : ZeroCycle X →+ Additive (IdeleGroup k F) :=
    ZeroCycle.lift fun x => Additive.ofMul (IdeleGroup.placeIdele (v x) (placeUniformizer (v x)))
  have ht (y : closedPoints X) :
      t (ZeroCycle.point y) = Additive.ofMul
        (IdeleGroup.placeIdele (v y) (placeUniformizer (v y))) :=
    ZeroCycle.lift_point _ y
  let π := ((toOpenCurveClasses v).comp IdeleClassGroup.mk).toAdditive
  have hπ : π.comp t = curveCycles c := by
    refine ZeroCycle.hom_ext (X := X) (A := CurveClasses c) (f := π.comp t)
      (g := curveCycles c) ?_
    intro x
    change π (t (ZeroCycle.point x)) = curveCycles c (ZeroCycle.point x)
    rw [ht, curveCycles_point]
    rfl
  refine ⟨(t d).toMul, DFunLike.congr_fun hπ d, fun x => ?_⟩
  let q : ZeroCycle X →+ ℤ := ⟨⟨fun b => b x, rfl⟩, fun _ _ => rfl⟩
  let u : Divisor k F →+ ℤ := ⟨⟨fun b => b (v x), rfl⟩, fun _ _ => rfl⟩
  have h : u.comp (IdeleGroup.divisor.toAdditive.comp t) = q := by
    classical
    apply ZeroCycle.hom_ext
    intro y
    change (IdeleGroup.divisor (t (ZeroCycle.point y)).toMul).toAdd (v x) = _
    rw [ht]
    change (IdeleGroup.divisor
      (IdeleGroup.placeIdele (v y) (placeUniformizer (v y)))).toAdd (v x) =
      Finsupp.single y (1 : ℤ) x
    rw [IdeleGroup.divisor_placeIdele, toAdd_ofAdd, order_placeUniformizer]
    simp only [Finsupp.single_apply, (closedPointPlace_injective c).eq_iff]
  exact DFunLike.congr_fun h d

omit [Finite k] in
/-- In both directions this uses the same rational function as the
classical idèle relation, with the local order defined by length. -/
theorem curveCycles_mem_boundary_iff (d : ZeroCycle X) :
    curveCycles c d ∈ curveBoundary c ↔ ∃ f : F, f ≠ 0 ∧ d = ZeroCycle.principal c f := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := LocallyOfFiniteType.isLocallyNoetherian c
  have ho (x : closedPoints X) (f : F) (hf : f ≠ 0) :
      (v x).ord f = ZeroCycle.principal c f x := by
    have hx : Order.coheight x.val = 1 := by
      rw [← relativeDimension_eq_sub_one_iff_coheight_eq_one (fieldChowSituation k) c
        (ZeroCycle.curve_dimension c) x.val, sub_self]
      exact relativeDimension_eq_zero_of_isClosed (fieldChowSituation k) (fun _ _ ↦ rfl)
        c x.val (mem_closedPoints_iff.mp x.property)
    exact (v x).ord_eq_scheme_ord hx (closedPointStalkValuationEquiv c x)
      (closedPointStalkValuationEquiv_toFunctionField c x) hf
  obtain ⟨a, ha, h⟩ := exists_interior_idele c d
  rw [← ha]
  change toOpenCurveClasses v (IdeleClassGroup.mk a) ∈ missingPlaceClasses v ↔ _
  rw [mem_missingPlaceClasses]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, f.ne_zero, Finsupp.ext fun x =>
      (h x).symm.trans ((hf x).trans (ho x _ f.ne_zero))⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨Units.mk0 f hf, fun x => (h x).trans (ho x f hf).symm⟩

end HigherDimensionalClassFieldTheory.Wiesend
