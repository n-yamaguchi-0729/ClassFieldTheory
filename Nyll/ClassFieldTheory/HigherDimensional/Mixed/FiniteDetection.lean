/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MarkedInert
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MovingPoints

/-! # Finite detection in discrete arithmetic quotients -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] [IsAffine X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)

local notation "R" C:max =>
  AddMonoidHom.range (φ.comp (push (ClosedCurve.base C) p (ClosedCurve.inclusion C)))

private def detectedSubgroup : AddSubgroup T where
  carrier := {a | ∃ s : Set (closedPoints X), s.Finite ∧ ∀ C : ClosedCurve p,
    (∀ x ∈ s, ∃ b : Spec (X.residueField x.val) ⟶ C.normalized,
      b ≫ C.inclusion = X.fromSpecResidueField x.val) → a ∈ R C}
  zero_mem' := ⟨∅, Set.finite_empty, fun _ _ ↦ AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    exact ⟨s ∪ t, hs.union ht, fun C h ↦ (R C).add_mem
      (ha C (fun x hx ↦ h x (.inl hx))) (hb C (fun x hx ↦ h x (.inr hx)))⟩
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, fun C h ↦ (R C).neg_mem (ha C h)⟩

include hφ hr in
/-- One horizontal curve sees any finite part of a discrete quotient while
inducing a surjection on any prescribed finite fundamental group quotient. -/
theorem exists_inert_detecting {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {G : Type w} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs₀ : Function.Surjective δ)
    {B : Set T} (hB : B.Finite) (hb : B ⊆ φ.range) :
    ∃ C : ClosedCurve p, ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      B ⊆ R C ∧
      ∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C.normalized)
        (s : fiber (w ≫ C.inclusion) ≅ fiber z),
        Function.Surjective (pullbackQuotient δ C.inclusion w s) := by
  have he : φ.range ≤ detectedSubgroup p φ := by
    apply range_le_of_points p φ hφ
    intro x
    have := p.arithmetic_finite_residueField x
    refine ⟨{x}, Set.finite_singleton x, fun C h ↦ ?_⟩
    obtain ⟨b, he⟩ := h x rfl
    refine ⟨fieldClass C.base (E := X.residueField x.val) b, ?_⟩
    rw [AddMonoidHom.comp_apply, push_fieldClass, he, fieldClass_fromSpecResidueField]
  have h (a : B) : a.val ∈ detectedSubgroup p φ := he (hb a.property)
  change ∀ a : B, ∃ s : Set (closedPoints X), s.Finite ∧ ∀ C : ClosedCurve p,
    (∀ x ∈ s, ∃ b : Spec (X.residueField x.val) ⟶ C.normalized,
      b ≫ C.inclusion = X.fromSpecResidueField x.val) → a.val ∈ R C at h
  choose s hs ha using h
  have := hB.to_subtype
  have := (Set.finite_iUnion hs).to_subtype
  obtain ⟨C, hn, hi, hx⟩ := exists_marked_inert_horizontal p hr (⋃ a, s a) δ hs₀
  refine ⟨C, hn, fun a h ↦ ha ⟨a, h⟩ C (fun x h' ↦ ?_), hi⟩
  exact hx ⟨x, Set.mem_iUnion.mpr ⟨⟨a, h⟩, h'⟩⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
