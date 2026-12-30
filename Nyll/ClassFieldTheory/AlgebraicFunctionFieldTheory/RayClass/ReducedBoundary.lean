/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorPoint
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedPowers
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Ordinary and principal units at the boundary of an open curve -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K) (m : Modulus k K)

/-- Images in the open curve class group of the congruence subgroups.
Depth zero gives all boundary units, and the reduced boundary modulus
gives the principal units. -/
def boundaryUnits : Subgroup (OpenCurveClasses v) :=
  (rayClassSubgroup m).map (toOpenCurveClasses v)

theorem isOpen_boundaryUnits [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] : IsOpen (boundaryUnits v m : Set (OpenCurveClasses v)) :=
  QuotientGroup.isOpenMap_coe _ (isOpen_rayClassSubgroup m)

theorem boundaryUnits_le_baseDegree_ker :
    boundaryUnits v m ≤ (openCurveBaseDegree v).toMonoidHom.ker := by
  rintro _ ⟨a, ha, rfl⟩
  exact rayClassSubgroup_le_degreeZero m ha

theorem boundaryUnits_le_zero : boundaryUnits v m ≤ boundaryUnits v 0 :=
  Subgroup.map_mono (rayClassSubgroup_antitone (by exact bot_le))

theorem interiorUnitClasses_le_rayClassSubgroup
    (h : ∀ i, m (v i) = 0) : interiorUnitClasses v ≤ rayClassSubgroup m := by
  apply Subgroup.map_mono
  intro a ha w
  by_cases hw : w ∈ Set.range v
  · obtain ⟨i, rfl⟩ := hw
    rw [h, localHigherUnitGroup_zero]
    exact ha.1 _
  · rw [ha.2 w hw]
    exact Subgroup.one_mem _

/-- Projection to the ray group, preserving the original divisor representatives. -/
def boundaryReduction (h : ∀ i, m (v i) = 0) : OpenCurveClasses v →* RayClassGroup m :=
  QuotientGroup.map _ _ (MonoidHom.id _) (interiorUnitClasses_le_rayClassSubgroup v m h)

theorem boundaryReduction_ker (h : ∀ i, m (v i) = 0) :
    (boundaryReduction v m h).ker = boundaryUnits v m := by
  apply le_antisymm
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact fun ha => ⟨a, (QuotientGroup.eq_one_iff a).mp ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (QuotientGroup.eq_one_iff a).mpr ha

theorem boundaryReduction_surjective (h : ∀ i, m (v i) = 0) :
    Function.Surjective (boundaryReduction v m h) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨toOpenCurveClasses v a, rfl⟩

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- Bound the contribution of all the residual units by a common exponent. -/
theorem pow_mem_boundaryUnits (hm : ∀ w, m w ≤ 1)
    (N : ℕ) (hN : ∀ w, m w ≠ 0 → Nat.card k ^ w.deg - 1 ∣ N)
    {a : OpenCurveClasses v} (ha : a ∈ boundaryUnits v 0) :
    a ^ N ∈ boundaryUnits v m := by
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := ha
  refine ⟨_, ⟨b ^ N, ?_, rfl⟩, by rw [map_pow, map_pow]⟩
  intro w
  have hw : b w ∈ localHigherUnitGroup w 0 := hb w
  change b w ^ N ∈ localHigherUnitGroup w (m w)
  by_cases h : m w = 0
  · rw [h]
    exact Subgroup.pow_mem _ hw N
  apply localHigherUnitGroup_antitone w (hm w)
  obtain ⟨r, hr⟩ := hN w h
  rw [hr, pow_mul]
  exact Subgroup.pow_mem _ (pow_residue_card_sub_one_mem w hw) r

/-- A discrete quotient kills the principal boundary units exactly when
all its ordinary boundary unit images have order prime to the characteristic. -/
theorem reduced_boundaryUnits_le_iff (hm : ∀ w, m w ≤ 1)
    (hz : ∀ w, m w = 0 → w ∈ Set.range v)
    (H : Subgroup (OpenCurveClasses v)) (ho : IsOpen (H : Set (OpenCurveClasses v))) :
    boundaryUnits v m ≤ H ↔
      ∀ a ∈ boundaryUnits v 0, ∃ n : ℕ, n.Coprime (ringChar k) ∧ a ^ n ∈ H := by
  constructor
  · intro h a ha
    let n := ∏ w ∈ m.support, (Nat.card k ^ w.deg - 1)
    refine ⟨n, Nat.coprime_prod_left_iff.mpr (fun w _ => coprime_residue_card_sub_one w),
      h (pow_mem_boundaryUnits v m hm n ?_ ha)⟩
    exact fun w hw => Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.mpr hw)
  intro h
  let B := H.comap (toOpenCurveClasses v)
  have hb : IsOpen (B : Set (IdeleClassGroup k K)) := ho.preimage QuotientGroup.continuous_mk
  obtain ⟨d, hd⟩ := exists_rayClassSubgroup_le B hb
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
  have hx' : x ∈ localHigherUnitGroup w 1 :=
    localHigherUnitGroup_antitone w (Nat.pos_of_ne_zero hw) hx
  have ha : openCurveLocal v w x ∈ boundaryUnits v 0 := by
    refine ⟨_, ((rayClassSubgroup_le_iff 0 _ (isOpen_rayClassSubgroup 0)).mp le_rfl w)
      (localHigherUnitGroup_antitone w (Nat.zero_le 1) hx'), rfl⟩
  obtain ⟨n, hn, hxn⟩ := h _ ha
  have hxp : (openCurveLocal v w x) ^ ringChar k ^ d w ∈ H := by
    rw [← map_pow]
    exact (rayClassSubgroup_le_iff d B hb).mp hd w (pow_char_mem w hx' (d w))
  let _ := IdeleClassGroup.commGroup k K
  let _ : CommGroup (OpenCurveClasses v) := QuotientGroup.Quotient.commGroup _
  let a := QuotientGroup.mk' H (openCurveLocal v w x)
  have h1 : a ^ n = 1 := by
    unfold a
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hxn
  have h2 : a ^ ringChar k ^ d w = 1 := by
    unfold a
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hxp
  have he : orderOf a = 1 := Nat.eq_one_of_dvd_coprimes (hn.pow_right _)
    (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  exact (QuotientGroup.eq_one_iff (N := H) (openCurveLocal v w x)).mp (orderOf_eq_one_iff.mp he)

end FunctionField.RayClass
