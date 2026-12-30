/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RestrictedPresentation
public import Nyll.ProCGroups.Abelian.DenseExtension
public import Nyll.ProCGroups.Abelian.OpenDenseComparison

/-! # Open subgroups of a presentation with dense curve subgroups

A continuous map on the restricted presentation extends first on
each curve. All the branch relations are already present there, so
the extended maps agree on their overlaps with the cycle group. -/

@[expose] public section

noncomputable section

open Topology ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend.Presentation

attribute [local instance] sumSpace sumGroup

variable {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    {D : Type*} [AddCommGroup D] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (a : ∀ i, P i → G i) (b : ∀ i, P i → D)
    (S : ∀ i, AddSubgroup (G i)) (ha : ∀ i x, a i x ∈ S i)

variable [TopologicalSpace D] [DiscreteTopology D]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalAddGroup (G i)]

variable (hs : ∀ i, Dense (S i : Set (G i)))

include hs in
omit [∀ i, IsTopologicalAddGroup (G i)] in
theorem dense_inclusion : DenseRange (inclusion a b S ha) := by
  let H := (inclusion a b S ha).range.topologicalClosure
  let q := QuotientAddGroup.mk' H
  have he : q = 0 := by
    refine hom_ext a b (B := Classes a b ⧸ H) (φ := q) (ψ := 0) ?_ ?_
    · intro d
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        ((inclusion a b S ha).range.le_topologicalClosure ⟨_, inclusion_cycles a b S ha d⟩)
    intro i x
    have hc : IsClosed (curve a b i ⁻¹' (H : Set (Classes a b))) :=
      (AddSubgroup.isClosed_topologicalClosure _).preimage (continuous_curve a b i)
    have ht : (S i : Set (G i)) ⊆ curve a b i ⁻¹' (H : Set (Classes a b)) :=
      fun y hy => (inclusion a b S ha).range.le_topologicalClosure
        ⟨_, inclusion_curve a b S ha i ⟨y, hy⟩⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (closure_minimal ht hc (hs i x))
  intro x
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he x)

include hs in
/-- Complete Hausdorff targets see exactly the same continuous maps.
This applies to discrete targets even when the quotient is infinite. -/
theorem existsUnique_extension {B : Type*} [AddCommGroup B] [UniformSpace B]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    (φ : Classes (restrictedBranch a S ha) b →+ B) (hφ : Continuous φ) :
    ∃! ψ : Classes a b →+ B, Continuous ψ ∧ ψ.comp (inclusion a b S ha) = φ := by
  let f := φ.comp (cycles (restrictedBranch a S ha) b)
  have ht (i : ι) : ∃ g : G i →+ B, Continuous g ∧
      ∀ x : S i, g x = φ (curve (restrictedBranch a S ha) b i x) :=
    (existsUnique_extend_addHom (hs i)
      (φ.comp (curve (restrictedBranch a S ha) b i)) (hφ.comp (continuous_curve _ _ i))).exists
  choose g hg hg' using ht
  have he (i : ι) (x : P i) : g i (a i x) = f (b i x) := by
    rw [show g i (a i x) = _ from hg' i (restrictedBranch a S ha i x), curve_point]
    rfl
  let ψ := lift a b f g he
  have hc : Continuous ψ := continuous_lift a b f g he hg
  have hψ : ψ.comp (inclusion a b S ha) = φ := by
    apply hom_ext (restrictedBranch a S ha) b
    · intro d
      rw [AddMonoidHom.comp_apply, inclusion_cycles]
      exact lift_cycles a b f g he d
    · intro i x
      rw [AddMonoidHom.comp_apply, inclusion_curve]
      exact (lift_curve a b f g he i x).trans (hg' i x)
  refine ⟨ψ, ⟨hc, hψ⟩, ?_⟩
  rintro χ ⟨hχ, heχ⟩
  exact DFunLike.coe_injective ((dense_inclusion a b S ha hs).equalizer hχ hc
    (congrArg DFunLike.coe (heχ.trans hψ.symm)))

/-- Pullback along the inclusion and the unique open extension are
mutually inverse and preserve inclusion in both directions. -/
def openOrderIso (ha : ∀ i x, a i x ∈ S i) (hs : ∀ i, Dense (S i : Set (G i))) :
    OpenAddSubgroup (Classes a b) ≃o OpenAddSubgroup (Classes (restrictedBranch a S ha) b) := by
  apply openOrderIsoOfDense (inclusion a b S ha) (continuous_inclusion a b S ha)
    (dense_inclusion a b S ha hs)
  intro U
  let Q := Classes (restrictedBranch a S ha) b ⧸ U.toAddSubgroup
  have : DiscreteTopology Q := QuotientAddGroup.discreteTopology U.isOpen
  have : WeaklyLocallyCompactSpace Q := by
    exact ⟨fun x => ⟨{x}, isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩⟩
  let : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
  have : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace Q := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace Q
  let q : Classes (restrictedBranch a S ha) b →+ Q := QuotientAddGroup.mk' U.toAddSubgroup
  obtain ⟨ψ, ⟨hc, he⟩, -⟩ := existsUnique_extension a b S ha hs q QuotientAddGroup.continuous_mk
  refine ⟨⟨ψ.ker, (isOpen_discrete {0}).preimage hc⟩, ?_⟩
  ext x
  change ψ.comp (inclusion a b S ha) x = 0 ↔ x ∈ U
  rw [he]
  exact QuotientAddGroup.eq_zero_iff x

end HigherDimensionalClassFieldTheory.Wiesend.Presentation
