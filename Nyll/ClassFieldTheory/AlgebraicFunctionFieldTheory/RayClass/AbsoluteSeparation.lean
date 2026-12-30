/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups

/-! # Separation by all ray moduli

The representatives satisfying individual congruences may differ by
principal idèles. Compactness of the integral idèles supplies a single
representative satisfying all the congruences simultaneously.
-/

public section

open AlgebraicCurve

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

namespace RayClass

/-- Arbitrarily deep principal units separate local elements. -/
theorem eq_one_of_mem_all_localHigherUnitGroup (v : Place k K) {a : v.adicCompletionˣ}
    (ha : ∀ n, a ∈ localHigherUnitGroup v n) : a = 1 := by
  let : ValuativeRel v.adicCompletion := placeCompletionValuativeRel v
  have : IsNonarchimedeanLocalField v.adicCompletion :=
    placeCompletion_isNonarchimedeanLocalField v
  by_contra h
  have hu : ({a}ᶜ : Set v.adicCompletionˣ) ∈ nhds (1 : v.adicCompletionˣ) :=
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h)
  obtain ⟨n, _, hn⟩ := LocalFieldTheory.exists_fieldPrincipalUnits_subset_of_mem_nhds
    v.adicCompletion _ hu
  exact hn (ha n) rfl

variable [HasPrincipalDivisors k K]

/-- A common idèle representative for a directed family of moduli. -/
theorem exists_representative_of_ray_congruences {I : Type*} [Nonempty I]
    (m : I → Modulus k K) (hm : Directed (· ≤ ·) m) (c : IdeleClassGroup k K)
    (hc : ∀ i, c ∈ rayClassSubgroup (m i)) :
    ∃ a : IdeleGroup k K, IdeleClassGroup.mk a = c ∧ ∀ i, a ∈ congruenceSubgroup (m i) := by
  have := IdeleClassGroup.t2Space (k := k) (K := K)
  let B := (IdeleClassGroup.mk (k := k) (K := K)) ⁻¹' {c}
  have hb : IsClosed B := isClosed_singleton.preimage QuotientGroup.continuous_mk
  let S (i : I) := (congruenceSubgroup (m i) : Set (IdeleGroup k K)) ∩ B
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨l, hi, hj⟩ := hm i j
    exact ⟨l, fun _ h ↦ ⟨congruenceSubgroup_antitone hi h.1, h.2⟩,
      fun _ h ↦ ⟨congruenceSubgroup_antitone hj h.1, h.2⟩⟩
  have hn (i : I) : (S i).Nonempty := by
    obtain ⟨a, ha, he⟩ := hc i
    exact ⟨a, ha, he⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hd hn
    (fun i ↦ (isCompact_congruenceSubgroup (m i)).inter_right hb)
    (fun i ↦ ((congruenceSubgroup (m i)).isClosed_of_isOpen
      (isOpen_congruenceSubgroup (m i))).inter hb)
  exact ⟨a, (Set.mem_iInter.mp ha (Classical.arbitrary I)).2, fun i ↦ (Set.mem_iInter.mp ha i).1⟩

/-- Ray congruence subgroups separate the original idèle classes. -/
theorem eq_one_of_mem_all_rayClassSubgroup (c : IdeleClassGroup k K)
    (hc : ∀ m : Modulus k K, c ∈ rayClassSubgroup m) : c = 1 := by
  classical
  obtain ⟨a, rfl, ha⟩ := exists_representative_of_ray_congruences id
    (fun m n ↦ ⟨m ⊔ n, le_sup_left, le_sup_right⟩) c hc
  have h : a = 1 := by
    apply IdeleGroup.ext
    intro v
    change a v = 1
    apply eq_one_of_mem_all_localHigherUnitGroup v
    intro n
    have h := ha (Finsupp.single v n) v
    simpa only [id_eq, Finsupp.single_eq_same] using h
  rw [h, map_one]

end RayClass

variable [HasPrincipalDivisors k K]

/-- In positive characteristic the full idèle class group embeds in the
absolute abelian Galois group via the original continuous Artin map. -/
theorem absoluteArtin_injective : Function.Injective (absoluteArtin k K) := by
  apply (injective_iff_map_eq_one (absoluteArtin k K)).mpr
  intro c hc
  exact RayClass.eq_one_of_mem_all_rayClassSubgroup c fun m ↦
    RayClass.absoluteArtin_ker_le_rayClassSubgroup m hc

end FunctionField
