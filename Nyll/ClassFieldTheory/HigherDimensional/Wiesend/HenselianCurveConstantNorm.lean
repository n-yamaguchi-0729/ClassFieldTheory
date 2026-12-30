/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveConstants
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNormQuotient

/-! # Norms of curves over different finite constant fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral isCurve_restrictConstants
  smooth_restrictConstants

variable (k : Type u) [Field k] [Finite k] {C : Type u} [Field C] [Finite C] [Algebra k C]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of C)) [IsCurve C c] [SmoothOfRelativeDimension 1 c]

local notation "r" => c ≫ Spec.algebraMap k C

theorem curveConstantEquiv_symm_mem_henselian_iff (a : CurveClasses c) :
    (curveConstantEquiv k c).symm a ∈ henselianCurveClasses r ↔ a ∈ henselianCurveClasses c := by
  rw [← curveConstantEquiv_mem_henselian_iff, ContinuousAddEquiv.apply_symm_apply]

/-- Changing constants identifies the actual henselian subgroups. -/
def henselianCurveConstantEquiv : henselianCurveClasses r ≃ₜ+ henselianCurveClasses c where
  toFun a := ⟨curveConstantEquiv k c a.val, (curveConstantEquiv_mem_henselian_iff k c _).mpr
    a.property⟩
  invFun a := ⟨(curveConstantEquiv k c).symm a.val,
    (curveConstantEquiv_symm_mem_henselian_iff k c _).mpr a.property⟩
  left_inv a := Subtype.ext ((curveConstantEquiv k c).symm_apply_apply a.val)
  right_inv a := Subtype.ext ((curveConstantEquiv k c).apply_symm_apply a.val)
  map_add' a b := Subtype.ext (map_add (curveConstantEquiv k c) a.val b.val)
  continuous_toFun :=
    ((curveConstantEquiv k c).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((curveConstantEquiv k c).symm.continuous.comp continuous_subtypeVal).subtype_mk _

theorem henselianCurveConstantEquiv_val (a : henselianCurveClasses r) :
    (henselianCurveConstantEquiv k c a).val = curveConstantEquiv k c a.val := rfl

variable {k} {Y : Scheme.{u}}
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (h : f ≫ d = c ≫ Spec.algebraMap k C)

/-- Pushforward along a morphism lying over a finite embedding of
the two ground fields. The norm is computed over the smaller field. -/
def curvePushConstants : CurveClasses c →ₜ+ CurveClasses d where
  toAddMonoidHom := (curvePush r d f h).comp (curveConstantEquiv k c).symm.toAddMonoidHom
  continuous_toFun := (continuous_curvePush r d f h).comp (curveConstantEquiv k c).symm.continuous

/-- This pushforward preserves the actual henselian boundary subgroup. -/
theorem curvePushConstants_henselian :
    henselianCurveClasses c ≤
      (henselianCurveClasses d).comap (curvePushConstants c d f h).toAddMonoidHom :=
  fun _ ha => curvePush_henselian r d f h
    ((curveConstantEquiv_symm_mem_henselian_iff k c _).mpr ha)

theorem curvePushConstants_cycles (a : ZeroCycle X) :
    let _ := LocallyOfFiniteType.jacobsonSpace d
    curvePushConstants c d f h (curveCycles c a) = curveCycles d (ZeroCycle.push f a) := by
  intro _
  change curvePush r d f h ((curveConstantEquiv k c).symm (curveCycles c a)) = _
  rw [← curveConstantEquiv_cycles k c, ContinuousAddEquiv.symm_apply_apply, curvePush_cycles]

/-- The induced norm on henselian groups over different finite fields. -/
def henselianCurvePushConstants : henselianCurveClasses c →ₜ+ henselianCurveClasses d where
  toAddMonoidHom := (henselianCurvePush r d f h).toAddMonoidHom.comp
    (henselianCurveConstantEquiv k c).symm.toAddMonoidHom
  continuous_toFun := (henselianCurvePush r d f h).continuous.comp
    (henselianCurveConstantEquiv k c).symm.continuous

theorem henselianCurvePushConstants_val (a : henselianCurveClasses c) :
    (henselianCurvePushConstants c d f h a).val = curvePushConstants c d f h a.val := rfl

theorem range_henselianCurvePushConstants :
    Set.range (henselianCurvePushConstants c d f h) =
      Set.range (henselianCurvePush r d f h) :=
  (henselianCurveConstantEquiv k c).symm.surjective.range_comp (henselianCurvePush r d f h)

theorem isOpen_henselianCurvePushConstants_range [IsFiniteEtale f] :
    IsOpen (Set.range (henselianCurvePushConstants c d f h)) := by
  rw [range_henselianCurvePushConstants]
  exact isOpen_henselianCurvePush_range r d f h

end HigherDimensionalClassFieldTheory.Wiesend
