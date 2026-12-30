/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Reciprocity
public import Nyll.ProCGroups.Abelian.ComponentReciprocity
public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The topology and the open subgroup correspondence in the flat case -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian Topology

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive G
local notation "ρ" => reciprocity p z
local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)

/-- Exactness of the arithmetic sequence, including the quotient topology. -/
structure ArithmeticSequence : Prop where
  /-- The only kernel is the identity component. -/
  kernel : (ρ).ker = D
  /-- Reciprocity is onto with the final topology. -/
  quotient : IsQuotientMap ρ

namespace ArithmeticSequence

variable {p z} (h : ArithmeticSequence p z)
include h

theorem surjective : Function.Surjective ρ := h.quotient.surjective

/-- The two directions are continuous for the quotient topology of the
original, possibly non-Hausdorff group. -/
def componentEquiv : (Classes p ⧸ D) ≃ₜ+ B := by
  let e := QuotientAddGroup.liftEquiv D (φ := ρ) h.surjective h.kernel.symm
  have he (a : Classes p) : e (QuotientAddGroup.mk a) = ρ a := rfl
  refine ⟨e, (QuotientAddGroup.isQuotientMap_mk D).continuous_iff.mpr
    (continuous_reciprocity p z), h.quotient.continuous_iff.mpr ?_⟩
  exact (QuotientAddGroup.isQuotientMap_mk D).continuous.congr
    fun a ↦ (e.symm_apply_eq.mpr (he a).symm).symm

@[simp]
theorem componentEquiv_mk (a : Classes p) :
    h.componentEquiv (QuotientAddGroup.mk a) = ρ a := rfl

@[simp]
theorem componentEquiv_symm_reciprocity (a : Classes p) :
    h.componentEquiv.symm (ρ a) = QuotientAddGroup.mk a :=
  h.componentEquiv.symm_apply_eq.mpr (h.componentEquiv_mk a).symm

theorem isOpenMap : IsOpenMap ρ :=
  h.componentEquiv.toHomeomorph.isOpenMap.comp (QuotientAddGroup.isOpenMap_coe (N := D))

/-- Every open subgroup corresponds, with no supplementary index hypothesis. -/
theorem corresponds (H : OpenAddSubgroup (Classes p)) : Corresponds ρ H.toAddSubgroup := by
  have : CompactSpace B := inferInstanceAs (CompactSpace G)
  apply corresponds_of_dense _ _ h.surjective.denseRange
  refine ⟨⟨H.toAddSubgroup.map ρ, h.isOpenMap _ H.isOpen⟩, ?_⟩
  change (H.toAddSubgroup.map ρ).comap ρ = _
  rw [AddSubgroup.comap_map_eq, h.kernel, sup_eq_left, component_eq_iInf]
  exact iInf_le _ H

omit h in
/-- Conversely an open correspondence and surjectivity provide both
exactness and the inverse topology. -/
theorem of_correspondence (hs : Function.Surjective ρ)
    (ho : ∀ H : OpenAddSubgroup (Classes p), Corresponds ρ H.toAddSubgroup) :
    ArithmeticSequence p z := by
  let r : Classes p →ₜ+ B := ⟨ρ, continuous_reciprocity p z⟩
  have : TotallyDisconnectedSpace B := by
    change TotallyDisconnectedSpace G
    exact ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have hv := fun H ↦ (ho H).1.exists
  obtain ⟨e, he⟩ := exists_component_equiv r hv hs
  refine ⟨ker_eq_component_of_openSubgroups r hv, ?_⟩
  have hq := e.toHomeomorph.isQuotientMap.comp (QuotientAddGroup.isQuotientMap_mk D)
  exact (show (⇑e ∘ QuotientAddGroup.mk) = ⇑(ρ) from funext he) ▸ hq

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
