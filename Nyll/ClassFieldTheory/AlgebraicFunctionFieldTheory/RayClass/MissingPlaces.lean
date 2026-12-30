/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorPoint
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedBoundary

/-! # Full boundary groups for the open function field class group -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    {I : Type*} (v : I → Place k K)

/-- Idèles whose valuations vanish at all interior places. -/
def zeroAtInterior : Subgroup (IdeleGroup k K) where
  carrier := {a | ∀ i, (IdeleGroup.divisor a).toAdd (v i) = 0}
  one_mem' := fun i => by rw [map_one]; rfl
  mul_mem' {a b} ha hb i := by rw [map_mul, toAdd_mul, add_apply, ha, hb, zero_add]
  inv_mem' {a} ha i := by rw [map_inv, toAdd_inv, neg_apply, ha, neg_zero]

theorem integralSubgroup_le_zeroAtInterior :
    IdeleGroup.integralSubgroup ≤ zeroAtInterior v := by
  intro a ha i
  rw [IdeleGroup.divisor_apply]
  exact (IdeleGroup.localOrder_eq_zero_iff _ _).mpr (ha _)

variable [HasPrincipalDivisors k K]

/-- The images of all local groups at the missing places. Interior
units already vanish in the open curve group. -/
def missingPlaceClasses : Subgroup (OpenCurveClasses v) :=
  ((zeroAtInterior v).map IdeleClassGroup.mk).map (toOpenCurveClasses v)

theorem isOpen_missingPlaceClasses :
    IsOpen (missingPlaceClasses v : Set (OpenCurveClasses v)) := by
  rw [missingPlaceClasses, Subgroup.coe_map, Subgroup.coe_map]
  apply QuotientGroup.isOpenMap_coe
  apply QuotientGroup.isOpenMap_coe
  exact Subgroup.isOpen_mono (integralSubgroup_le_zeroAtInterior v)
    IdeleGroup.isOpen_integralSubgroup

theorem mem_missingPlaceClasses (a : IdeleGroup k K) :
    toOpenCurveClasses v (IdeleClassGroup.mk a) ∈ missingPlaceClasses v ↔
      ∃ f : Kˣ, ∀ i, (IdeleGroup.divisor a).toAdd (v i) = (v i).ord (f : K) := by
  have hu : interiorUnits v ≤ zeroAtInterior v :=
    fun _ h => integralSubgroup_le_zeroAtInterior v h.1
  have h : interiorUnitClasses v ≤ (zeroAtInterior v).map IdeleClassGroup.mk :=
    Subgroup.map_mono hu
  change IdeleClassGroup.mk a ∈ (missingPlaceClasses v).comap (toOpenCurveClasses v) ↔ _
  rw [missingPlaceClasses, Subgroup.comap_map_eq, show (toOpenCurveClasses v).ker = _ from
    QuotientGroup.ker_mk' (interiorUnitClasses v), sup_eq_left.mpr h]
  change a ∈ ((zeroAtInterior v).map IdeleClassGroup.mk).comap IdeleClassGroup.mk ↔ _
  rw [Subgroup.comap_map_eq, show (IdeleClassGroup.mk (k := k) (K := K)).ker = _ from
    QuotientGroup.ker_mk' (IdeleGroup.principalSubgroup k K), Subgroup.mem_sup]
  constructor
  · rintro ⟨b, hb, _, ⟨f, rfl⟩, rfl⟩
    refine ⟨f, fun i => ?_⟩
    rw [map_mul, toAdd_mul, add_apply, hb i, zero_add]
    exact IdeleGroup.divisor_principalIdele_apply f (v i)
  · rintro ⟨f, hf⟩
    let b := IdeleGroup.principalIdele k K f
    refine ⟨a / b, ?_, b, ⟨f, rfl⟩, div_mul_cancel _ _⟩
    intro i
    rw [map_div, toAdd_div, sub_apply, hf, sub_eq_zero]
    exact (IdeleGroup.divisor_principalIdele_apply f (v i)).symm

theorem missingPlaceClasses_eq_bot (h : Function.Surjective v) :
    missingPlaceClasses v = ⊥ := by
  apply bot_unique
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨a, ⟨?_, fun w hw => (hw (h w)).elim⟩, rfl⟩
  intro w
  obtain ⟨i, rfl⟩ := h w
  apply (IdeleGroup.localOrder_eq_zero_iff (v i) (a (v i))).mp
  rw [← IdeleGroup.divisor_apply]
  exact ha i

/-- Entire local factors outside the open, and all unit groups,
vanish upon passage to the ordinary Chow group. -/
theorem openCurveLocal_mem_missingPlaceClasses (w : Place k K) (a : w.adicCompletionˣ)
    (ha : w ∉ Set.range v ∨ a ∈ w.adicCompletionIntegers.units) :
    openCurveLocal v w a ∈ missingPlaceClasses v := by
  classical
  refine ⟨_, ⟨IdeleGroup.placeIdele w a, ?_, rfl⟩, rfl⟩
  intro i
  rw [IdeleGroup.divisor_placeIdele, toAdd_ofAdd]
  rcases ha with h | h
  · exact Finsupp.single_eq_of_ne (fun he => h ⟨i, he⟩)
  · rw [(IdeleGroup.localOrder_eq_zero_iff _ _).mpr h, Finsupp.single_zero, zero_apply]

theorem boundaryUnits_le_missingPlaceClasses (m : Modulus k K) :
    boundaryUnits v m ≤ missingPlaceClasses v := by
  apply Subgroup.map_mono
  apply Subgroup.map_mono
  exact (congruenceSubgroup_antitone (bot_le : (0 : Modulus k K) ≤ m)).trans
    (by
      change congruenceSubgroup (0 : Modulus k K) ≤ _
      rw [congruenceSubgroup_zero]
      exact integralSubgroup_le_zeroAtInterior v)

end FunctionField.RayClass
