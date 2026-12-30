/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRay
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNorm
import Nyll.EtaleFundamentalGroups.Inertia.PartialPlaceRestriction
import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces

/-! # Norms commute with reduction at every boundary modulus

Pull the modulus back with the actual ramification indices of the
function-field extension. No separability condition is imposed. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f] (h : f ≫ d = c)

local notation "E" => X.functionField
local notation "K" => Y.functionField
local notation "v" => closedPointPlace c
local notation "w" => closedPointPlace d

variable (m : CurveModulus d) (hm : ∀ y, m (closedPointPlace d y) = 0)

/-- The pullback modulus with its ramification multiplicities. -/
def curvePullbackModulus : CurveModulus c := by
  let _ : Algebra k E := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  let _ : Algebra K E := (f.denseFieldMap f.denseRange).toAlgebra
  have : IsScalarTower k K E := curveFieldTower c d f h
  have : FiniteDimensional K E := finite_curveField c d f h
  exact pullbackDivisor E m

local notation "n₀" => curvePullbackModulus c d f h m

include hm in
theorem curvePullbackModulus_interior (x : closedPoints X) : n₀ (v x) = 0 := by
  let _ : Algebra k E := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  let _ : Algebra K E := (f.denseFieldMap f.denseRange).toAlgebra
  have : IsScalarTower k K E := curveFieldTower c d f h
  have : FiniteDimensional K E := finite_curveField c d f h
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  have hi (x : closedPoints X) : (v x).restrict K ∈ Set.range w := by
    have := LocallyOfFiniteType.jacobsonSpace d
    let y : closedPoints Y := ⟨f x.val, f.closedPoints_subset_preimage_closedPoints x.property⟩
    have he := closedPointSourcePlace_restrict d c _ (fromSpecStalk_genericPoint_comp_base d)
      _ (fromSpecStalk_genericPoint_comp_base c) f
      (Spec_functionFieldMap_fromSpecStalk f f.denseRange).symm x y rfl
    rw [closedPointSourcePlace_fromSpecStalk, closedPointSourcePlace_fromSpecStalk] at he
    exact ⟨y, he.symm⟩
  exact pullbackDivisor_zero_at_interior w v hi m hm x

local notation "hn₀" => curvePullbackModulus_interior c d f h m hm

omit [LocallyOfFiniteType f] in
include h in
theorem curveFieldNorm_mem_rayClassSubgroup :
    let _ : Algebra k E := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    rayClassSubgroup n₀ ≤ (rayClassSubgroup m).comap (curveFieldNorm c d f h) := by
  intro src tgt cv dv
  let _ : Algebra K E := (f.denseFieldMap f.denseRange).toAlgebra
  have : IsScalarTower k K E := curveFieldTower c d f h
  have : FiniteDimensional K E := finite_curveField c d f h
  have := essFiniteType_functionField d
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k K)
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨_, norm_mem_congruenceSubgroup m b hb, rfl⟩

/-- The classical ray norm, expressed in the intrinsic fields of
the curves with no choice of rational function. -/
def curveRayNorm : CurveRayClasses c n₀ →+ CurveRayClasses d m := by
  let _ : Algebra k E := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  have := curveFunctionField c
  have := curveFunctionField d
  let g := QuotientGroup.map (rayClassSubgroup n₀) (rayClassSubgroup m)
    (curveFieldNorm c d f h) (curveFieldNorm_mem_rayClassSubgroup c d f h m)
  exact g.toAdditive

omit [LocallyOfFiniteType f] in
/-- Under any rational presentation the intrinsic norm is the
classical ray norm of the actual extension. -/
theorem curveRayNorm_eq_rayNorm :
    let _ : Algebra k E := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    let _ : Algebra K E := (f.denseFieldMap f.denseRange).toAlgebra
    let _ := curveFieldTower c d f h
    let _ := finite_curveField c d f h
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K],
      curveRayNorm c d f h m = (rayNorm (L := E) m).toAdditive := by
  intro src tgt cv dv ext tower fin alg s ff
  rfl

theorem curveRayNorm_curveRayMap (a : CurveClasses c) :
    curveRayNorm c d f h m (curveRayMap c n₀ hn₀ a) =
      curveRayMap d m hm (curvePush c d f h a) := by
  let _ : Algebra k E := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  have := curveFunctionField c
  have := curveFunctionField d
  obtain ⟨b, hb⟩ := surjective_openCurveIdele v a.toMul
  have he : (curveIdeleClass c (FunctionField.IdeleClassGroup.mk b)).toAdd = a :=
    congrArg Additive.ofMul hb
  have he' := curvePush_ideleClass c d f h (FunctionField.IdeleClassGroup.mk b)
  rw [← he, he']
  rfl

theorem curveRayNorm_henselianCurveRayMap (a : henselianCurveClasses c) :
    curveRayNorm c d f h m (henselianCurveRayMap c n₀ hn₀ a) =
      henselianCurveRayMap d m hm (henselianCurvePush c d f h a) :=
  curveRayNorm_curveRayMap c d f h m hm a.val

include hm in
theorem henselianCurvePush_mem_rayUnits :
    henselianCurveRayUnits c n₀ ≤ (henselianCurveRayUnits d m).comap
      (henselianCurvePush c d f h).toAddMonoidHom := by
  rw [← henselianCurveRayMap_ker c n₀ hn₀, ← henselianCurveRayMap_ker d m hm]
  intro a ha
  change henselianCurveRayMap d m hm (henselianCurvePush c d f h a) = 0
  rw [← curveRayNorm_henselianCurveRayMap, AddMonoidHom.mem_ker.mp ha, map_zero]

/-- The norm computed directly on the henselian congruence quotients. -/
def henselianCurveRayNorm (hm : ∀ y, m (closedPointPlace d y) = 0) :
    (henselianCurveClasses c ⧸ henselianCurveRayUnits c n₀) →+
      (henselianCurveClasses d ⧸ henselianCurveRayUnits d m) :=
  QuotientAddGroup.map _ _ (henselianCurvePush c d f h).toAddMonoidHom
    (henselianCurvePush_mem_rayUnits c d f h m hm)

/-- Reduction intertwines the henselian norm with the classical norm. -/
theorem henselianCurveRayEquiv_norm
    (a : henselianCurveClasses c ⧸ henselianCurveRayUnits c n₀) :
    henselianCurveRayEquiv d m hm (henselianCurveRayNorm c d f h m hm a) =
      curveRayNorm c d f h m (henselianCurveRayEquiv c n₀ hn₀ a) := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
  exact (curveRayNorm_henselianCurveRayMap c d f h m hm b).symm

end HigherDimensionalClassFieldTheory.Wiesend
