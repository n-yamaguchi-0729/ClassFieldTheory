/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRay
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianRayBasis
import Nyll.ProCGroups.Abelian.ComponentTopology

/-! # Arbitrary boundary exponents and the topology of curve classes

The ray subgroups for moduli with support exactly the complement
of the curve form a neighbourhood basis. Their subfamily of positive
multiples of the reduced boundary is already cofinal. -/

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

/-- A modulus with positive exponents at all missing places and zero
exponents at every interior place. -/
def IsBoundaryModulus (m : CurveModulus c) : Prop :=
  ∀ t, m t = 0 ↔ t ∈ Set.range v

omit [Finite k] in
theorem IsBoundaryModulus.interior {m : CurveModulus c} (hm : IsBoundaryModulus c m)
    (x : closedPoints X) : m (v x) = 0 := (hm _).mpr (Set.mem_range_self x)

theorem isBoundaryModulus_reduced : IsBoundaryModulus c (reducedBoundary c) :=
  (reducedBoundary_spec c).2

theorem isBoundaryModulus_nsmul {n : ℕ} (hn : 0 < n) :
    IsBoundaryModulus c (n • reducedBoundary c) := by
  intro t
  rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hn.ne',
    (reducedBoundary_spec c).2]

/-- Uniform positive exponents bound any prescribed boundary modulus. -/
theorem exists_le_nsmul_reducedBoundary (m : CurveModulus c) (hm : ∀ x, m (v x) = 0) :
    ∃ n : ℕ, 0 < n ∧ m ≤ n • reducedBoundary c := by
  let d := m.support.sup m
  refine ⟨d + 1, Nat.succ_pos _, (Finsupp.le_iff _ _).mpr fun t ht => ?_⟩
  have he : reducedBoundary c t ≠ 0 := by
    intro h
    obtain ⟨x, rfl⟩ := ((reducedBoundary_spec c).2 t).mp h
    exact (Finsupp.mem_support_iff.mp ht) (hm x)
  have hu : reducedBoundary c t = 1 := Nat.le_antisymm ((reducedBoundary_spec c).1 t)
    (Nat.one_le_iff_ne_zero.mpr he)
  rw [smul_apply, smul_eq_mul, hu, mul_one]
  exact (Finset.le_sup (f := m) ht).trans (Nat.le_succ d)

theorem exists_curveRayUnits_le (H : AddSubgroup (CurveClasses c))
    (hH : IsOpen (H : Set (CurveClasses c))) :
    ∃ m : CurveModulus c, IsBoundaryModulus c m ∧ curveRayUnits c m ≤ H := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  let U := (Subgroup.toAddSubgroup (G := OpenCurveClasses v)).symm H
  obtain ⟨m, hm, hu⟩ := exists_boundaryUnits_le v U hH
  obtain ⟨n, hn, he⟩ := exists_le_nsmul_reducedBoundary c m hm
  exact ⟨_, isBoundaryModulus_nsmul c hn, (curveRayUnits_antitone c he).trans hu⟩

/-- Ordinary open subgroups, without any bound on their index, suffice
for the full topology. -/
theorem nonarchimedean_curveClasses : NonarchimedeanAddGroup (CurveClasses c) := by
  have := locallyCompact_curveClasses c
  have := totallyDisconnected_curveClasses c
  exact ProCGroups.Abelian.nonarchimedean_of_totallyDisconnected _

/-- The actual congruence filtration is a basis for the topology. -/
theorem hasBasis_curveRayUnits :
    (𝓝 (0 : CurveClasses c)).HasBasis (IsBoundaryModulus c)
      (fun m => (curveRayUnits c m : Set (CurveClasses c))) := by
  have := nonarchimedean_curveClasses c
  refine Filter.hasBasis_iff.mpr fun U => ⟨fun hU => ?_, ?_⟩
  · obtain ⟨H, hH⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
    obtain ⟨m, hm, he⟩ := exists_curveRayUnits_le c H.toAddSubgroup H.isOpen
    exact ⟨m, hm, Set.Subset.trans he hH⟩
  rintro ⟨m, _, hm⟩
  exact Filter.mem_of_superset ((isOpen_curveRayUnits c m).mem_nhds (AddSubgroup.zero_mem _)) hm

/-- Each henselian neighbourhood contains the congruence subgroup for
a modulus supported exactly on the missing places. -/
theorem hasBasis_henselianCurveRayUnits :
    (𝓝 (0 : henselianCurveClasses c)).HasBasis (IsBoundaryModulus c)
      (fun m => (henselianCurveRayUnits c m : Set (henselianCurveClasses c))) := by
  rw [nhds_subtype_eq_comap]
  exact (hasBasis_curveRayUnits c).comap Subtype.val

/-- One can also use the countable system of all positive multiples. -/
theorem hasBasis_curveRayUnits_nsmul :
    (𝓝 (0 : CurveClasses c)).HasBasis (fun n : ℕ => 0 < n)
      (fun n => (curveRayUnits c (n • reducedBoundary c) : Set (CurveClasses c))) := by
  refine Filter.hasBasis_iff.mpr fun U => ⟨fun hU => ?_, ?_⟩
  · obtain ⟨m, hm, he⟩ := (hasBasis_curveRayUnits c).mem_iff.mp hU
    obtain ⟨n, hn, hle⟩ := exists_le_nsmul_reducedBoundary c m (hm.interior c)
    exact ⟨n, hn, Set.Subset.trans (curveRayUnits_antitone c hle) he⟩
  rintro ⟨n, hn, he⟩
  exact (hasBasis_curveRayUnits c).mem_iff.mpr ⟨_, isBoundaryModulus_nsmul c hn, he⟩

theorem hasBasis_henselianCurveRayUnits_nsmul :
    (𝓝 (0 : henselianCurveClasses c)).HasBasis (fun n : ℕ => 0 < n) (fun n =>
      (henselianCurveRayUnits c (n • reducedBoundary c) : Set (henselianCurveClasses c))) := by
  rw [nhds_subtype_eq_comap]
  exact (hasBasis_curveRayUnits_nsmul c).comap Subtype.val

end HigherDimensionalClassFieldTheory.Wiesend
