/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorPoint
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedBoundary

/-! # Detection of ray subgroups at the omitted places

The higher units at an interior place disappear in the open curve
class group. An open subgroup therefore contains a ray subgroup exactly
when it contains the specified local images at the omitted places. -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K) (m : Modulus k K)

/-- Local criterion at the boundary, including arbitrary wild exponents. -/
theorem boundaryUnits_le_iff_localHigherUnitGroup
    (H : Subgroup (OpenCurveClasses v)) (ho : IsOpen (H : Set (OpenCurveClasses v))) :
    boundaryUnits v m ≤ H ↔ ∀ P, P ∉ Set.range v →
      localHigherUnitGroup P (m P) ≤ H.comap (openCurveLocal v P).toMonoidHom := by
  rw [boundaryUnits, Subgroup.map_le_iff_le_comap, rayClassSubgroup_le_iff m _
    (ho.preimage QuotientGroup.continuous_mk)]
  refine ⟨fun h P _ => h P, ?_⟩
  intro h P
  by_cases hp : P ∈ Set.range v
  · obtain ⟨i, rfl⟩ := hp
    intro x hx
    have hu := localHigherUnitGroup_antitone (v i) (Nat.zero_le (m (v i))) hx
    rw [localHigherUnitGroup_zero] at hu
    change toOpenCurveClasses v (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) x)) ∈ H
    have he : toOpenCurveClasses v (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) x)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (placeIdele_mem_interiorUnitClasses v i x hu)
    rw [he]
    exact H.one_mem
  exact h P hp

end FunctionField.RayClass
