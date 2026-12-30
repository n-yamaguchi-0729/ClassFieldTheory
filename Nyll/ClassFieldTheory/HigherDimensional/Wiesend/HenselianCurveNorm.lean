/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveArtinNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveComparison
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ContractedCurve
import Nyll.SchemeTheory.Morphisms.ConstantCurveExtension
import Nyll.EtaleFundamentalGroups.Inertia.PartialPlaceRestriction
import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces

/-! # The henselian norm map on a smooth curve -/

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
    (f : X ⟶ Y) [LocallyOfFiniteType f] (h : f ≫ d = c)

local notation "L" => X.functionField
local notation "K" => Y.functionField
local notation "v" => closedPointPlace c
local notation "w" => closedPointPlace d

theorem curvePush_henselian_of_dominant [IsDominant f] :
    henselianCurveClasses c ≤ (henselianCurveClasses d).comap (curvePush c d f h) := by
  let _ : Algebra k L := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  have := curveFunctionField c
  have := curveFunctionField d
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  have := curveFieldTower c d f h
  have := finite_curveField c d f h
  have := essFiniteType_functionField d
  have hi (x : closedPoints X) : (v x).restrict K ∈ Set.range w := by
    have := LocallyOfFiniteType.jacobsonSpace d
    let y : closedPoints Y := ⟨f x.val, f.closedPoints_subset_preimage_closedPoints x.property⟩
    have he := closedPointSourcePlace_restrict d c _ (fromSpecStalk_genericPoint_comp_base d)
      _ (fromSpecStalk_genericPoint_comp_base c) f
      (Spec_functionFieldMap_fromSpecStalk f f.denseRange).symm x y rfl
    rw [closedPointSourcePlace_fromSpecStalk, closedPointSourcePlace_fromSpecStalk] at he
    exact ⟨y, he.symm⟩
  intro b hb
  change b.toMul ∈ henselianOpenCurveClasses v at hb
  obtain ⟨a, ha, he⟩ := hb
  have he' : (curveIdeleClass c (FunctionField.IdeleClassGroup.mk a)).toAdd = b :=
    congrArg Additive.ofMul he
  change (curvePush c d f h b).toMul ∈ henselianOpenCurveClasses w
  erw [← he', curvePush_ideleClass]
  exact ⟨_, norm_mem_henselianIdeles (IsCurveOver.trdeg_eq_one k K) w v hi ha, rfl⟩

/-- A contraction maps even the complete classes into divisor classes. -/
theorem curvePush_range_of_contracted (hf : (Set.range f).Subsingleton) :
    (curvePush c d f h).range ≤ (curveCycles d).range := by
  have := LocallyOfFiniteType.jacobsonSpace d
  obtain ⟨g, hg, hk, hg'⟩ := exists_contracted_transfer c d f h hf
  let z := Y.genericExtensionMorphism (SeparableClosure K)
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  let ρ := curveArtin d z
  have he : (fun a => ρ (curvePush c d f h a)) = (fun a => ρ (curveEquiv d (g a))) := by
    apply (curveCycles_dense c).equalizer
      ((continuous_curveArtin d z).comp (continuous_curvePush c d f h))
      ((continuous_curveArtin d z).comp ((curveEquiv d).continuous.comp hg))
    funext a
    change ρ (curvePush c d f h (curveCycles c a)) = ρ (curveEquiv d (g (curveCycles c a)))
    rw [curvePush_cycles, hg', curveEquiv_cycles]
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := (curveCycles_dense c).exists_mem_open
    ((isOpen_discrete {curveDegree c a}).preimage (continuous_curveDegree c)) ⟨a, rfl⟩
  have hb' : curveDegree c (curveCycles c b) = curveDegree c a := hb
  have hu : g (curveCycles c b) = g a := by
    rw [← sub_eq_zero, ← map_sub]
    exact hk (AddMonoidHom.mem_ker.mpr (by rw [map_sub, hb', sub_self]))
  refine ⟨ZeroCycle.push f b, ?_⟩
  apply injective_curveArtin d z
  exact ((congrArg ρ (curveEquiv_cycles d _)).symm.trans
    (congrArg (fun u => ρ (curveEquiv d u)) ((hg' b).symm.trans hu))).trans (congrFun he a).symm

/-- The two cases together also cover nonproper morphisms. -/
theorem curvePush_henselian :
    henselianCurveClasses c ≤ (henselianCurveClasses d).comap (curvePush c d f h) := by
  by_cases hf : (Set.range f).Subsingleton
  · intro a _
    have hmem : curvePush c d f h a ∈ (curvePush c d f h).range := ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := curvePush_range_of_contracted c d f h hf hmem
    change curvePush c d f h a ∈ henselianCurveClasses d
    rw [← hb]
    exact curveCycles_mem_henselianCurveClasses d b
  have := f.isDominant_of_nonconstant_to_curve
    (IsCurve.topologicalKrullDim_eq_one (f := d)).le hf
  exact curvePush_henselian_of_dominant c d f h

/-- The induced continuous homomorphism on henselian groups. -/
def henselianCurvePush : henselianCurveClasses c →ₜ+ henselianCurveClasses d where
  toAddMonoidHom := ((curvePush c d f h).comp (henselianCurveClasses c).subtype).codRestrict _
    fun a => curvePush_henselian c d f h a.property
  continuous_toFun := ((continuous_curvePush c d f h).comp continuous_subtypeVal).subtype_mk _

theorem henselianCurvePush_val (a : henselianCurveClasses c) :
    (henselianCurvePush c d f h a).val = curvePush c d f h a.val := rfl

end HigherDimensionalClassFieldTheory.Wiesend
