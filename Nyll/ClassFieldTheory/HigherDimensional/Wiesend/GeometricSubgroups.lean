/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DegreeIndex
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeZeroRestriction

/-! # Geometric open subgroups and realization of finite quotients -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend.GeometricSequence

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] [IsSeparated p]
    {z : Spec (.of Ω) ⟶ X} (h : GeometricSequence p z)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z

include h

omit [IsSeparated p] in
theorem compact : IsCompact ((degree p).ker : Set (Classes p)) := by
  obtain ⟨e, _⟩ := h.degreeZero
  have := compactSpace_degreeKernel (profiniteDegree p z)
  exact isCompact_iff_compactSpace.mpr (e.symm.toHomeomorph.compactSpace)

variable (H : AddSubgroup (Classes p)) (ho : IsOpen (H : Set (Classes p)))

include ho in
omit [IsSeparated p] in
/-- The degree criterion for an arbitrary open subgroup, including one
which contains no element of positive degree. -/
theorem finite_quotient_iff : Finite (Classes p ⧸ H) ↔ H.map (degree p) ≠ ⊥ := by
  have hd : (degree p).range ≠ ⊥ := by
    obtain ⟨t, ht⟩ := exists_positive_cycle p
    intro he
    have hm : degree p (cycles p t) ∈ (degree p).range := ⟨_, rfl⟩
    rw [he, AddSubgroup.mem_bot, degree_cycles] at hm
    exact ht.ne' hm
  rw [finite_quotient_iff_degree _ H hd, and_iff_right]
  let K := (degree p).ker
  have : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  have ho' : IsOpen (H.addSubgroupOf K : Set K) := ho.preimage continuous_subtypeVal
  have := QuotientAddGroup.discreteTopology ho'
  have : Finite (K ⧸ H.addSubgroupOf K) := finite_of_compact_of_discrete
  change (H.addSubgroupOf K).index ≠ 0
  rw [← AddSubgroup.finiteIndex_iff, AddSubgroup.finiteIndex_iff_finite_quotient]
  exact this

include ho in
/-- The specified quotient, with its original quotient map, is induced by
a continuous surjection from the abelianized fundamental group. -/
theorem exists_quotient [Finite (Classes p ⧸ H)] :
    ∃ φ : G →ₜ* Multiplicative (Classes p ⧸ H), Function.Surjective φ ∧
      ∀ a, (φ (ρ a).toMul).toAdd = QuotientAddGroup.mk' H a := by
  have : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have := QuotientAddGroup.discreteTopology ho
  have : Finite (Classes p ⧸ (QuotientAddGroup.mk' H).ker) := by
    rw [QuotientAddGroup.ker_mk']
    infer_instance
  obtain ⟨ψ, ⟨hc, he⟩, _⟩ :=
    existsUnique_geometric_extension (degree p) ρ (profiniteDegree p z)
      (profiniteDegree_reciprocity p z) (continuous_reciprocity p z) h.injective
      (dense_reciprocity p z) h.compact (QuotientAddGroup.mk' H) QuotientAddGroup.continuous_mk
  refine ⟨⟨ψ.toMultiplicativeRight, hc⟩, ?_, fun a ↦ DFunLike.congr_fun he a⟩
  intro b
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective H b.toAdd
  exact ⟨(ρ a).toMul, Multiplicative.toAdd.injective ((DFunLike.congr_fun he a).trans ha)⟩

end HigherDimensionalClassFieldTheory.Wiesend.GeometricSequence
