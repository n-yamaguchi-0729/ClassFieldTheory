/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Recovering a noncompact group from discrete quotients

A single compact kernel permits passage from compatible quotient
classes to a common representative. The kernels shrink to zero, so
the resulting bijection recovers the original topology as well. -/

@[expose] public section

noncomputable section

open ProCGroups.InverseSystems Topology

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] instAddCommGroupAddInverseLimit

variable (S : InverseSystem (I := ℕ)) [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
    [∀ i, DiscreteTopology (S.X i)]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A]
    (q : ∀ i, A →ₜ+ S.X i) (hc : S.CompatibleMaps fun i => q i)
    (hs : ∀ i, Function.Surjective (q i))
    (hk : IsCompact ((q 0).toAddMonoidHom.ker : Set A))
    (hb : ∀ U ∈ 𝓝 (0 : A), ∃ i, ∀ a, q i a = 0 → a ∈ U)

include hs hk in
omit [T2Space A] in
theorem surjective_rayLift_of_compact_ker : Function.Surjective (S.addGroupLift q hc) := by
  intro x
  let U (i : ℕ) : Set A := (q i) ⁻¹' {S.projection i x}
  have hmono (i : ℕ) : U (i + 1) ⊆ U i := by
    intro a ha
    change q i a = S.projection i x
    change q (i + 1) a = S.projection (i + 1) x at ha
    have ht : S.map (Nat.le_succ i) (q (i + 1) a) = q i a :=
      congrFun (hc i (i + 1) (Nat.le_succ _)) a
    rw [← ht, ha, S.projection_compatible]
  have hn (i : ℕ) : (U i).Nonempty := hs i (S.projection i x)
  have h0 : IsCompact (U 0) := by
    obtain ⟨b, he⟩ := hs 0 (S.projection 0 x)
    have hu : U 0 = (fun a => a + b) '' ((q 0).toAddMonoidHom.ker : Set A) := by
      ext a
      change q 0 a = S.projection 0 x ↔ _
      constructor
      · intro ha
        exact ⟨a - b, show q 0 (a - b) = 0 by rw [map_sub, ha, he, sub_self], sub_add_cancel a b⟩
      · rintro ⟨d, hd, rfl⟩
        change q 0 d = 0 at hd
        rw [map_add, hd, zero_add, he]
    rw [hu]
    exact hk.image (continuous_id.add continuous_const)
  obtain ⟨a, ha⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U hmono hn h0
      (fun i => isClosed_singleton.preimage (q i).continuous)
  exact ⟨a, S.ext fun i => Set.mem_iInter.mp ha i⟩

include hb in
omit [IsTopologicalAddGroup A] [∀ i, DiscreteTopology (S.X i)] in
theorem injective_rayLift_of_cofinal : Function.Injective (S.addGroupLift q hc) := by
  apply (S.injective_addGroupLift_iff q hc).mpr
  intro a ha
  by_contra h
  have hu := (isClosed_singleton (x := a)).isOpen_compl.mem_nhds
    (show (0 : A) ∈ ({a} : Set A)ᶜ from Ne.symm h)
  obtain ⟨i, hi⟩ := hb _ hu
  exact hi a (ha i) rfl

/-- The inverse limit also retains a discrete infinite quotient,
provided the initial kernel is compact. -/
def rayLiftEquiv (hs : ∀ i, Function.Surjective (q i))
    (hk : IsCompact ((q 0).toAddMonoidHom.ker : Set A))
    (hb : ∀ U ∈ 𝓝 (0 : A), ∃ i, ∀ a, q i a = 0 → a ∈ U) : A ≃ₜ+ S.inverseLimit := by
  let e := AddEquiv.ofBijective (S.addGroupLift q hc)
    ⟨injective_rayLift_of_cofinal S q hc hb, surjective_rayLift_of_compact_ker S q hc hs hk⟩
  refine ⟨e, (S.addGroupLift q hc).continuous, ?_⟩
  change Continuous e.symm
  apply continuous_of_tendsto_nhds_zero e.symm
  intro U hU
  obtain ⟨i, hi⟩ := hb U hU
  have h0 : (S.projection i) ⁻¹' ({0} : Set (S.X i)) ∈ 𝓝 (0 : S.inverseLimit) :=
    ((isOpen_discrete _).preimage (S.continuous_projection i)).mem_nhds rfl
  change e.symm ⁻¹' U ∈ 𝓝 (0 : S.inverseLimit)
  refine Filter.mem_of_superset h0 fun x hx => hi (e.symm x) ?_
  change S.projection i (e (e.symm x)) = 0
  rw [e.apply_symm_apply]
  exact hx

theorem projection_rayLiftEquiv (i : ℕ) (a : A) :
    S.projection i (rayLiftEquiv S q hc hs hk hb a) = q i a := rfl

end HigherDimensionalClassFieldTheory.Wiesend
