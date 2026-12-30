/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.WildMonodromy
public import Nyll.ProCGroups.Abelian.ComponentQuotient

/-! # Exactness and topology for arithmetic tame reciprocity -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X R : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive G
local notation "ρ" => reciprocity p z

open Topology

local notation "H" => relativeWild p g
local notation "C" => RelativeClasses p g
local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)
local notation "Dᵣ" => AddSubgroup.connectedComponentOfZero C
local notation "q" => relativeQuotient p g
local notation "N" => wildMonodromy p g z
local notation "Π" => RelativeAbelian p g z

section Components

omit [IsIntegral X]

theorem comap_relativeComponent : (Dᵣ).comap q = (H ⊔ D).topologicalClosure := by
  rw [comap_component_of_open q (continuous_relativeQuotient p g)
    QuotientAddGroup.isOpenMap_coe, relativeQuotient_ker]

instance : NonarchimedeanAddGroup (C ⧸ Dᵣ) := by
  let f := (QuotientAddGroup.mk' Dᵣ).comp q
  have hc : Continuous f := QuotientAddGroup.continuous_mk.comp (continuous_relativeQuotient p g)
  have ho : IsOpenMap f := QuotientAddGroup.isOpenMap_coe.comp QuotientAddGroup.isOpenMap_coe
  apply nonarchimedean_of_component_le_ker f hc ho
  change D ≤ (QuotientAddGroup.mk' Dᵣ).ker.comap q
  rw [QuotientAddGroup.ker_mk', comap_relativeComponent]
  exact le_sup_right.trans (AddSubgroup.le_topologicalClosure _)

end Components

/-- Arithmetic reciprocity modulo relative wild inertia. -/
def relativeReciprocity : C →+ Π :=
  QuotientAddGroup.map H N ρ (by
    rw [← AddSubgroup.map_le_iff_le_comap, wildMonodromy_eq]
    exact AddSubgroup.le_topologicalClosure _)

local notation "r" => relativeReciprocity p g z

@[simp]
theorem relativeReciprocity_mk (a : Classes p) :
    r (q a) = QuotientAddGroup.mk' N (ρ a) := rfl

theorem continuous_relativeReciprocity : Continuous r :=
  continuous_coinduced_dom.2 (QuotientAddGroup.continuous_mk.comp (continuous_reciprocity p z))

theorem relativeReciprocity_point (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    r (q (cycles p (ZeroCycle.point x))) =
      QuotientAddGroup.mk' N (Additive.ofMul (closedPointFrobenius z x)) := by
  intro _
  rw [relativeReciprocity_mk, reciprocity_point]

/-- Exactness including the final topology on the target. -/
structure RelativeSequence : Prop where
  /-- The whole kernel is connected. -/
  kernel : (r).ker = Dᵣ
  /-- The target carries the quotient topology. -/
  quotient : IsQuotientMap r

namespace RelativeSequence

variable {p g z} (h : RelativeSequence p g z)

include h

theorem surjective : Function.Surjective r := h.quotient.surjective

/-- The topological isomorphism in the flat case of Kerz–Schmidt 8.12. -/
def componentEquiv : (C ⧸ Dᵣ) ≃ₜ+ Π := by
  let e := QuotientAddGroup.liftEquiv Dᵣ (φ := r) h.surjective h.kernel.symm
  have he (a : C) : e (QuotientAddGroup.mk a) = r a := rfl
  refine ⟨e, (QuotientAddGroup.isQuotientMap_mk Dᵣ).continuous_iff.mpr
    (continuous_relativeReciprocity p g z), h.quotient.continuous_iff.mpr ?_⟩
  exact (QuotientAddGroup.isQuotientMap_mk Dᵣ).continuous.congr
    fun a ↦ (e.symm_apply_eq.mpr (he a).symm).symm

@[simp]
theorem componentEquiv_mk (a : C) : h.componentEquiv (QuotientAddGroup.mk a) = r a := rfl

@[simp]
theorem componentEquiv_symm_reciprocity (a : C) :
    h.componentEquiv.symm (r a) = QuotientAddGroup.mk a :=
  h.componentEquiv.symm_apply_eq.mpr (h.componentEquiv_mk a).symm

theorem isOpenMap : IsOpenMap r :=
  h.componentEquiv.toHomeomorph.isOpenMap.comp (QuotientAddGroup.isOpenMap_coe («N» := Dᵣ))

end RelativeSequence

variable {p z} (hs : ArithmeticSequence p z)
include hs

theorem ArithmeticSequence.comap_wildMonodromy :
    (N).comap ρ = (H ⊔ D).topologicalClosure := by
  rw [wildMonodromy_eq]
  have he : ((H).map ρ).topologicalClosure.comap ρ =
      (((H).map ρ).comap ρ).topologicalClosure := by
    exact SetLike.coe_injective
      (hs.isOpenMap.preimage_closure_eq_closure_preimage (continuous_reciprocity p z)
        (((H).map ρ) : Set B))
  rw [he, AddSubgroup.comap_map_eq, hs.kernel]

/-- Quotienting by relative principal units preserves the topologically
exact arithmetic sequence even when their image is not closed. -/
theorem ArithmeticSequence.relative : RelativeSequence p g z := by
  constructor
  · apply AddSubgroup.comap_injective (surjective_relativeQuotient p g)
    rw [comap_relativeComponent, ← hs.comap_wildMonodromy g]
    ext a
    change r (q a) = 0 ↔ ρ a ∈ N
    exact QuotientAddGroup.eq_zero_iff _
  · have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
    exact hq.of_comp_iff.mp ((QuotientAddGroup.isQuotientMap_mk N).comp hs.quotient)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
