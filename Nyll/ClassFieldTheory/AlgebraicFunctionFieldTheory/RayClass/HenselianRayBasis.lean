/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianRay
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Basis

/-! # Removing interior exponents from a modulus -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K)

/-- Any open subgroup containing the image of the congruence subgroup
also contains the image after deleting all exponents at interior places. -/
theorem boundaryUnits_drop_interior (H : Subgroup (OpenCurveClasses v))
    (ho : IsOpen (H : Set (OpenCurveClasses v))) (m : Modulus k K)
    (hm : boundaryUnits v m ≤ H) :
    ∃ n : Modulus k K, (∀ i, n (v i) = 0) ∧
      (∀ t, t ∉ Set.range v → n t = m t) ∧ boundaryUnits v n ≤ H := by
  classical
  let n := m.filter (fun t => t ∉ Set.range v)
  have he (i : I) : n (v i) = 0 :=
    Finsupp.filter_apply_neg _ _ (not_not.mpr (Set.mem_range_self i))
  have he' (t : Place k K) (ht : t ∉ Set.range v) : n t = m t :=
    Finsupp.filter_apply_pos _ _ ht
  refine ⟨n, he, he', ?_⟩
  let U := H.comap (toOpenCurveClasses v)
  have hu : IsOpen (U : Set (IdeleClassGroup k K)) := ho.preimage QuotientGroup.continuous_mk
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (rayClassSubgroup_le_iff n U hu).mpr
  have hloc := (rayClassSubgroup_le_iff m U hu).mp
    (Subgroup.map_le_iff_le_comap.mp hm)
  intro t
  by_cases ht : t ∈ Set.range v
  · obtain ⟨i, rfl⟩ := ht
    rw [he, localHigherUnitGroup_zero]
    intro x hx
    change toOpenCurveClasses v (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) x)) ∈ H
    have h1 := (QuotientGroup.eq_one_iff _).mpr (placeIdele_mem_interiorUnitClasses v i x hx)
    exact (show toOpenCurveClasses v (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) x)) = 1
      from h1) ▸ H.one_mem
  rw [he' t ht]
  exact hloc t

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- The boundary congruence subgroups are cofinal in all open subgroups. -/
theorem exists_boundaryUnits_le (H : Subgroup (OpenCurveClasses v))
    (ho : IsOpen (H : Set (OpenCurveClasses v))) :
    ∃ m : Modulus k K, (∀ i, m (v i) = 0) ∧ boundaryUnits v m ≤ H := by
  obtain ⟨n, hn⟩ := exists_rayClassSubgroup_le (H.comap (toOpenCurveClasses v))
    (ho.preimage QuotientGroup.continuous_mk)
  obtain ⟨m, hm, _, hle⟩ := boundaryUnits_drop_interior v H ho n
    (Subgroup.map_le_iff_le_comap.mpr hn)
  exact ⟨m, hm, hle⟩

end FunctionField.RayClass
