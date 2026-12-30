/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayBasis

/-! # Transition maps, degree and the unbounded boundary filtration -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve Topology
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

variable (m : CurveModulus c)

/-- The classical ray group has its usual commutative group structure. -/
abbrev curveRayAddCommGroup : AddCommGroup (CurveRayClasses c m) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  let _ := FunctionField.IdeleClassGroup.commGroup k F
  let _ : CommGroup (RayClassGroup m) := QuotientGroup.Quotient.commGroup _
  exact inferInstanceAs (AddCommGroup (Additive (RayClassGroup m)))

theorem discreteTopology_curveRayClasses : DiscreteTopology (CurveRayClasses c m) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  exact QuotientGroup.discreteTopology (isOpen_rayClassSubgroup m)

/-- The original degree, with values in the integers, on a ray group. -/
def curveRayDegree : CurveRayClasses c m →+ ℤ := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact (FunctionField.RayClass.degree m).toAdditive

theorem finite_curveRayDegree_ker : Finite (curveRayDegree c m).ker := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  exact FunctionField.RayClass.finite_degreeZero m

omit [Finite k] in
theorem curveRayDegree_map (hm : ∀ x, m (v x) = 0) (a : CurveClasses c) :
    curveRayDegree c m (curveRayMap c m hm a) = curveDegree c a := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  obtain ⟨x, hx⟩ := surjective_openCurveIdele v a.toMul
  rw [← show Additive.ofMul (openCurveIdele v x) = a from congrArg Additive.ofMul hx]
  rfl

omit [Finite k] in
theorem curveRayDegree_henselianMap (hm : ∀ x, m (v x) = 0) (a : henselianCurveClasses c) :
    curveRayDegree c m (henselianCurveRayMap c m hm a) = curveDegree c a.val :=
  curveRayDegree_map c m hm a.val

omit [Finite k] in
theorem curveRayUnits_le_degree_ker : curveRayUnits c m ≤ (curveDegree c).ker := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact fun _ ha => boundaryUnits_le_baseDegree_ker v m ha

theorem isCompact_curveRayUnits : IsCompact (curveRayUnits c m : Set (CurveClasses c)) :=
  (isCompact_curveDegree_ker c).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen _ (isOpen_curveRayUnits c m))
    (curveRayUnits_le_degree_ker c m)

variable {m} {n l : CurveModulus c}

/-- Lowering the exponents keeps the same idèle representative. -/
def curveRayTransition (h : m ≤ n) :
    CurveRayClasses c n →+ CurveRayClasses c m := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  let g := QuotientGroup.map (rayClassSubgroup n) (rayClassSubgroup m)
    (MonoidHom.id _) (rayClassSubgroup_antitone h)
  exact g.toAdditive

omit [Finite k] in
theorem curveRayTransition_map (h : m ≤ n) (hm : ∀ x, m (v x) = 0) (hn : ∀ x, n (v x) = 0)
    (a : CurveClasses c) :
    curveRayTransition c h (curveRayMap c n hn a) = curveRayMap c m hm a := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  obtain ⟨x, hx⟩ := surjective_openCurveIdele v a.toMul
  rw [← show Additive.ofMul (openCurveIdele v x) = a from congrArg Additive.ofMul hx]
  rfl

omit [Finite k] in
theorem curveRayTransition_henselianMap (h : m ≤ n) (hm : ∀ x, m (v x) = 0)
    (hn : ∀ x, n (v x) = 0) (a : henselianCurveClasses c) :
    curveRayTransition c h (henselianCurveRayMap c n hn a) =
      henselianCurveRayMap c m hm a := curveRayTransition_map c h hm hn a.val

omit [Finite k] in
theorem curveRayTransition_refl (a : CurveRayClasses c m) :
    curveRayTransition c (le_refl m) a = a := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) a.toMul
  rw [← show Additive.ofMul (QuotientGroup.mk' (rayClassSubgroup m) x) = a from
    congrArg Additive.ofMul hx]
  rfl

omit [Finite k] in
theorem curveRayTransition_comp (h : m ≤ n) (h' : n ≤ l) (a : CurveRayClasses c l) :
    curveRayTransition c h (curveRayTransition c h' a) = curveRayTransition c (h.trans h') a := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup l) a.toMul
  rw [← show Additive.ofMul (QuotientGroup.mk' (rayClassSubgroup l) x) = a from
    congrArg Additive.ofMul hx]
  rfl

omit [Finite k] in
theorem curveRayDegree_transition (h : m ≤ n) (a : CurveRayClasses c n) :
    curveRayDegree c m (curveRayTransition c h a) = curveRayDegree c n a := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup n) a.toMul
  rw [← show Additive.ofMul (QuotientGroup.mk' (rayClassSubgroup n) x) = a from
    congrArg Additive.ofMul hx]
  rfl

/-- The modulus of level zero imposes no congruence. Level one is
the reduced boundary, and larger levels allow wild ramification. -/
def curveRayModulus (i : ℕ) : CurveModulus c := i • reducedBoundary c

theorem curveRayModulus_interior (i : ℕ) (x : closedPoints X) :
    curveRayModulus c i (v x) = 0 := by
  rw [curveRayModulus, smul_apply, ((reducedBoundary_spec c).2 _).mpr
    (Set.mem_range_self x), smul_zero]

theorem curveRayModulus_mono : Monotone (curveRayModulus c) := by
  intro i j hij
  exact Finsupp.le_def.mpr fun t => by
    rw [curveRayModulus, curveRayModulus, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hij

end HigherDimensionalClassFieldTheory.Wiesend
