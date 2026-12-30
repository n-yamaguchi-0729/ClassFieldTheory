/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedBoundary
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification

/-! # Separate principal-unit contributions to an open curve class group -/

@[expose] public section

noncomputable section

open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K) (m : Modulus k K)

/-- Image of the principal units of a single place in the class group. -/
def principalImage (w : Place k K) : Subgroup (OpenCurveClasses v) :=
  (localHigherUnitGroup w 1).map (openCurveLocal v w).toMonoidHom

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

theorem principalImage_le (hm : ∀ w, m w ≤ 1) (w : Place k K) :
    principalImage v w ≤ boundaryUnits v m := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, ((rayClassSubgroup_le_iff m _ (isOpen_rayClassSubgroup m)).mp le_rfl w)
    (localHigherUnitGroup_antitone w (hm w) ha), rfl⟩

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
/-- Local detection of the reduced boundary subgroup in discrete quotients. -/
theorem boundaryUnits_le_of_principalImage (hz : ∀ w, m w = 0 → w ∈ Set.range v)
    (H : Subgroup (OpenCurveClasses v)) (ho : IsOpen (H : Set (OpenCurveClasses v)))
    (h : ∀ w, principalImage v w ≤ H) :
    boundaryUnits v m ≤ H := by
  let B := H.comap (toOpenCurveClasses v)
  have hb : IsOpen (B : Set (IdeleClassGroup k K)) := ho.preimage QuotientGroup.continuous_mk
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (rayClassSubgroup_le_iff m B hb).mpr
  intro w x hx
  by_cases hw : m w = 0
  · obtain ⟨i, rfl⟩ := hz w hw
    rw [hw, localHigherUnitGroup_zero] at hx
    change toOpenCurveClasses v (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) x)) ∈ H
    have he : toOpenCurveClasses v (IdeleClassGroup.mk (IdeleGroup.placeIdele (v i) x)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (placeIdele_mem_interiorUnitClasses v i x hx)
    rw [he]
    exact H.one_mem
  exact h w ⟨x, localHigherUnitGroup_antitone w (Nat.pos_of_ne_zero hw) hx, rfl⟩

/-- Projecting the local Artin image agrees with applying curve reciprocity
to the single principal-unit subgroup. -/
theorem principalImage_iff {H : Type*} (w : Place k K)
    (f : Additive (OpenCurveClasses v) → H) (q : localAbsoluteAbelianProfinite K → H)
    (he : ∀ a, f (Additive.ofMul (toOpenCurveClasses v a)) = q (absoluteArtin k K a))
    (x : H) :
    (∃ b ∈ placeArtinUnitImage w 1, q b = x) ↔
      ∃ a ∈ (Subgroup.toAddSubgroup (G := OpenCurveClasses v)) (principalImage v w), f a = x := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, he (IdeleClassGroup.mk (IdeleGroup.placeIdele w a))⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (he (IdeleClassGroup.mk (IdeleGroup.placeIdele w a))).symm⟩

end FunctionField.RayClass
