/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperFamily
public import Nyll.ProCGroups.Abelian.DegreeDiscreteQuotient

/-! # Exactness and finiteness for tame classes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

local notation "ρ" => tameReciprocity p z
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (tameProfiniteDegree p z))

/-- The part of the open subgroup assertion that concerns only tame classes. -/
def TameCorrespondence : Prop :=
  ∀ H : OpenAddSubgroup (Classes p), wildSubgroup p ≤ H.toAddSubgroup →
    H.toAddSubgroup.map (degree p) ≠ ⊥ → Corresponds (reciprocity p z) H.toAddSubgroup

/-- All the absolute degree assertions in the geometric part of
Kerz–Schmidt 8.3, with both degree-zero groups finite. -/
structure TameSequence : Prop where
  /-- The kernel is trivial before completion. -/
  injective : Function.Injective ρ
  /-- A tame element comes from classes precisely for integral degree. -/
  exact : Function.Exact ρ (degreeModInt.comp δ)
  /-- Every obstruction occurs. -/
  surjective : Function.Surjective (degreeModInt.comp δ)
  /-- Degree-zero classes form a finite group. -/
  finite : Finite (tameDegree p).ker
  /-- The degree kernel in the abelian tame fundamental group is finite. -/
  finiteKernel : Finite (δ).ker
  /-- Reciprocity identifies these finite groups. -/
  degreeZero : ∃ e : (tameDegree p).ker ≃ₜ+ (δ).ker, ∀ a, (e a).val = ρ a.val

variable {p z}

omit [IsSeparated p] [QuasiCompact p] in
theorem OpenCorrespondence.tame (h : OpenCorrespondence p z) : TameCorrespondence p z :=
  fun H _ => h H

theorem tameSequence_of_finite (hi : Function.Injective ρ) (hf : Finite (tameDegree p).ker) :
    TameSequence p z := by
  obtain ⟨t, ht⟩ := exists_positive_cycle p
  have ht' : 0 < tameDegree p (tameQuotient p (cycles p t)) := by
    rwa [tameDegree_mk, degree_cycles]
  have hc : Continuous ρ := continuous_of_discreteTopology
  have hk : IsCompact ((tameDegree p).ker : Set (TameClasses p)) :=
    (Set.toFinite _).isCompact
  obtain ⟨e, he⟩ := exists_degree_zero_equiv (tameDegree p) ρ (tameProfiniteDegree p z)
    (tameDegree_reciprocity p z) hc hi (dense_tameReciprocity p z) hk ht'
  refine ⟨hi, exact_of_compact_degree_zero (tameDegree p) ρ (tameProfiniteDegree p z)
    (tameDegree_reciprocity p z) hc (dense_tameReciprocity p z) hk ht', ?_, hf,
    Finite.of_surjective e e.surjective, e, he⟩
  intro x
  obtain ⟨g, rfl⟩ := degreeObstruction_surjective p z x
  exact ⟨Additive.ofMul (toTame p z g.toMul), rfl⟩

/-- One discrete quotient, obtained by adjoining the multiples of a
single positive class, suffices for the entire exact sequence. -/
theorem tameSequence_of_corresponds {t : Classes p} (ht : 0 < degree p t)
    (h : Corresponds (reciprocity p z) (wildSubgroup p ⊔ AddSubgroup.zmultiples t)) :
    TameSequence p z := by
  obtain ⟨hf, hi⟩ := finite_degree_kernel_of_corresponds (degree p) (reciprocity p z)
    (wildSubgroup p) (wildSubgroup_le_degree_ker p) ht h
  refine tameSequence_of_finite ((injective_iff_map_eq_zero _).mpr ?_) hf
  intro x hx
  obtain ⟨a, rfl⟩ := surjective_tameQuotient p x
  have ha : degree p a = 0 := by
    apply zHat_intCast_injective
    rw [← tameDegree_mk, ← tameDegree_reciprocity p z, hx, toMul_zero, map_one,
      toAdd_one, Int.cast_zero]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply hi a ha
  rw [← wildMonodromy_eq]
  exact (toTame_eq_one_iff p z (reciprocity p z a).toMul).mp hx

theorem TameCorrespondence.sequence (h : TameCorrespondence p z) : TameSequence p z := by
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  let t := cycles p a
  have ht : 0 < degree p t := by rwa [show t = cycles p a from rfl, degree_cycles]
  let H := wildSubgroup p ⊔ AddSubgroup.zmultiples t
  have ho : IsOpen (H : Set (Classes p)) :=
    AddSubgroup.isOpen_mono le_sup_left (isOpen_wildSubgroup p)
  apply tameSequence_of_corresponds ht
  apply h ⟨H, ho⟩ le_sup_left
  intro he
  have hm : degree p t ∈ H.map (degree p) :=
    ⟨t, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples t), rfl⟩
  exact ht.ne' (show degree p t ∈ (⊥ : AddSubgroup ℤ) from he ▸ hm)

end HigherDimensionalClassFieldTheory.Wiesend
