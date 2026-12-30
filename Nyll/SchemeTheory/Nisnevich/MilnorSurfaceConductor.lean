/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPrincipalComparison

/-! # Comparing congruences by a fixed conductor

For a finite birational extension the conductor is nonzero. Multiplying the
extension of *any* ideal by this single ideal suffices for descent of its
congruence condition. This also covers the unit ideal. -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor.Modification

open DVR

variable (A S : Type u) [CommRing A] [CommRing S] [Algebra A S]

/-- The largest ideal of the overring contained in the image of the base. -/
def conductorIdeal : Ideal S where
  carrier := {x | ∀ b : S, ∃ a : A, algebraMap A S a = x * b}
  zero_mem' b := ⟨0, by rw [map_zero, zero_mul]⟩
  add_mem' := by
    intro x y hx hy b
    obtain ⟨a, ha⟩ := hx b
    obtain ⟨a', ha'⟩ := hy b
    exact ⟨a + a', by rw [map_add, ha, ha', add_mul]⟩
  smul_mem' := by
    intro x y hy b
    obtain ⟨a, ha⟩ := hy (x * b)
    exact ⟨a, by rw [ha, smul_eq_mul, mul_left_comm, mul_assoc]⟩

variable {A}

theorem mem_conductorIdeal_iff (a : A) :
    algebraMap A S a ∈ conductorIdeal A S ↔ CarriesInto S (⊤ : Ideal A) a := by
  constructor
  · intro h b
    obtain ⟨r, hr⟩ := h b
    exact ⟨r, Submodule.mem_top, hr⟩
  · intro h b
    obtain ⟨r, _, hr⟩ := h b
    exact ⟨r, hr⟩

theorem exists_mem_of_mem_conductor_mul (I : Ideal A) {y : S}
    (h : y ∈ conductorIdeal A S * I.map (algebraMap A S)) :
    ∃ a ∈ I, algebraMap A S a = y := by
  have hy : y ∈ I • (conductorIdeal A S).restrictScalars A := by
    rw [← Ideal.smul_restrictScalars, Ideal.smul_eq_mul, mul_comm]
    exact h
  refine Submodule.smul_induction_on (p := fun z => ∃ a ∈ I, algebraMap A S a = z) hy ?_ ?_
  · intro a ha b hb
    obtain ⟨r, hr⟩ := (show b ∈ conductorIdeal A S from hb) 1
    exact ⟨a * r, I.mul_mem_right _ ha, by rw [map_mul, hr, mul_one, Algebra.smul_def]⟩
  · intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, I.add_mem ha hb, map_add _ _ _⟩

variable (F : Type u) [Field F] [Algebra A F] [Algebra S F] [IsScalarTower A S F]

include F in
theorem conductorIdeal_ne_bot [IsDomain A] [IsFractionRing A F] [IsFractionRing S F]
    [Module.Finite A S] : conductorIdeal A S ≠ ⊥ := by
  obtain ⟨a, ha, hc⟩ := exists_conductor_inside S F (⊤ : Ideal A) top_ne_bot
  intro he
  have h := (mem_conductorIdeal_iff S a).mpr hc
  rw [he, Submodule.mem_bot] at h
  apply ha
  apply IsFractionRing.injective A F
  rw [IsScalarTower.algebraMap_apply A S F a, h, map_zero, map_zero]

theorem principal_le_map (I : Ideal A) :
    principal F I ≤ principal F (I.map (algebraMap A S)) := by
  intro x hx
  obtain ⟨a, ha, he⟩ := (mem_principal F I x).mp hx
  refine (mem_principal F _ x).mpr ⟨Units.map (algebraMap A S).toMonoidHom a, ?_, ?_⟩
  · change algebraMap A S (a : A) - 1 ∈ I.map (algebraMap A S)
    simpa only [map_sub, map_one] using Ideal.mem_map_of_mem (algebraMap A S) ha
  · rw [IsScalarTower.algebraMap_apply A S F] at he
    exact he

theorem principal_conductor_mul_le [IsLocalHom (algebraMap A S)] (I : Ideal A) :
    principal F (conductorIdeal A S * I.map (algebraMap A S)) ≤ principal F I := by
  intro x hx
  obtain ⟨u, hu, he⟩ := (mem_principal F _ x).mp hx
  obtain ⟨a, ha, h⟩ := exists_mem_of_mem_conductor_mul S I hu
  have e : algebraMap A S (1 + a) = u := by rw [map_add, map_one, h, add_sub_cancel]
  have v := isUnit_of_map_unit (algebraMap A S) (1 + a) (e.symm ▸ u.isUnit)
  refine (mem_principal F I x).mpr ⟨v.unit, ?_, ?_⟩
  · rw [v.unit_spec, add_sub_cancel_left]
    exact ha
  · rw [v.unit_spec, IsScalarTower.algebraMap_apply A S F, e, he]

end AlgebraicGeometry.RingMilnor.Modification
