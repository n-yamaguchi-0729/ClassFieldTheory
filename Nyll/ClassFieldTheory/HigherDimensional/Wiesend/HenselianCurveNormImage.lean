/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNormImage
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnits
import Nyll.EtaleFundamentalGroups.Inertia.PartialPlaceRestriction
import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusChainAssembly

/-! # Actual norm subgroups for finite étale morphisms of curves -/

public section


universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsFiniteEtale f] (h : f ≫ d = c)

local notation "L" => X.functionField
local notation "K" => Y.functionField
local notation "v" => closedPointPlace c
local notation "w" => closedPointPlace d

/-- The places omitted by the curve form a finite set. -/
theorem finite_compl_closedPointPlace :
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    (Set.range w)ᶜ.Finite := by
  intro base
  refine (reducedBoundary d).support.finite_toSet.subset fun t ht => ?_
  exact Finsupp.mem_support_iff.mpr fun he => ht (((reducedBoundary_spec d).2 t).mp he)

include h in
private theorem curvePush_norm_image :
    IsOpen (Set.range (curvePush c d f h)) ∧
      (curvePush c d f h).range.comap (henselianCurveClasses d).subtype =
        (henselianCurvePush c d f h).toAddMonoidHom.range := by
  have : IsIntegral X := inferInstance
  have : IsIntegral Y := inferInstance
  have : Surjective f := IsFiniteEtale.surjective f
  have : IsDominant f := ⟨f.surjective.denseRange⟩
  let _ : Algebra k L := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  have := curveFunctionField c
  have := curveFunctionField d
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  have : IsScalarTower k K L := curveFieldTower c d f h
  have : FiniteDimensional K L := finite_curveField c d f h
  have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  have := essFiniteType_functionField d
  have : Algebra.IsSeparable K L :=
    (isSeparable_functionField_iff_residueField f).mpr inferInstance
  have hi (x : closedPoints X) : (v x).restrict K ∈ Set.range w := by
    have := LocallyOfFiniteType.jacobsonSpace d
    let y : closedPoints Y := ⟨f x.val, f.closedPoints_subset_preimage_closedPoints x.property⟩
    have he := closedPointSourcePlace_restrict d c _ (fromSpecStalk_genericPoint_comp_base d)
      _ (fromSpecStalk_genericPoint_comp_base c) f
      (Spec_functionFieldMap_fromSpecStalk f f.denseRange).symm x y rfl
    rw [closedPointSourcePlace_fromSpecStalk, closedPointSourcePlace_fromSpecStalk] at he
    exact ⟨y, he.symm⟩
  have hd := IsCurveOver.trdeg_eq_one k K
  have hp (a : CurveClasses c) :
      (curvePush c d f h a).toMul = openCurveNorm w v hi hd a.toMul := by
    obtain ⟨b, hb⟩ := surjective_openCurveIdele v a.toMul
    have he : (curveIdeleClass c (FunctionField.IdeleClassGroup.mk b)).toAdd = a :=
      congrArg Additive.ofMul hb
    erw [← he, curvePush_ideleClass]
    rfl
  constructor
  · have he : (fun a => curvePush c d f h a) =
        (fun a : CurveClasses c => Additive.ofMul (openCurveNorm w v hi hd a.toMul)) :=
      funext fun a => congrArg Additive.ofMul (hp a)
    rw [show Set.range (curvePush c d f h) = _ from congrArg Set.range he]
    exact isOpen_openCurveNorm_range w v hi hd (finite_compl_closedPointPlace d)
  ext a
  constructor
  · rintro ⟨b, hb⟩
    have hm : (⟨a.val.toMul, a.property⟩ : henselianOpenCurveClasses w) ∈
        (openCurveNorm w v hi hd).range.comap (henselianOpenCurveClasses w).subtype :=
      ⟨b.toMul, (hp b).symm.trans (congrArg Additive.toMul hb)⟩
    rw [comap_openCurveNorm_range w v hi hd (finite_compl_closedPointPlace d)] at hm
    obtain ⟨y, hy⟩ := hm
    refine ⟨⟨Additive.ofMul y.val, y.property⟩, Subtype.ext ?_⟩
    exact congrArg Additive.ofMul ((hp (Additive.ofMul y.val)).trans (congrArg Subtype.val hy))
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, rfl⟩

/-- The completed norm image is open, including at wild boundary places. -/
theorem isOpen_curvePush_range :
    IsOpen (Set.range (curvePush c d f h)) :=
  (curvePush_norm_image c d f h).1

/-- The inverse image of the completed norm subgroup is the actual
norm subgroup on henselian curve classes. -/
theorem comap_curvePush_range :
    (curvePush c d f h).range.comap (henselianCurveClasses d).subtype =
      (henselianCurvePush c d f h).toAddMonoidHom.range :=
  (curvePush_norm_image c d f h).2

/-- The norm image is open in the henselian class group. -/
theorem isOpen_henselianCurvePush_range :
    IsOpen (Set.range (henselianCurvePush c d f h)) := by
  change IsOpen ((henselianCurvePush c d f h).toAddMonoidHom.range :
    Set (henselianCurveClasses d))
  rw [← comap_curvePush_range c d f h]
  exact (isOpen_curvePush_range c d f h).preimage continuous_subtypeVal

end HigherDimensionalClassFieldTheory.Wiesend
