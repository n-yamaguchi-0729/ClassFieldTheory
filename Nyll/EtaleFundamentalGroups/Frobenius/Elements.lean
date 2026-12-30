/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Functoriality

/-! # Nonabelian Frobenius elements at finite-field-valued points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X)

/-- A representative of the arithmetic Frobenius of a field-valued point
before passing to the abelianization. The path may be chosen freely. -/
def IsFieldFrobenius (g : π₁ᵉᵗ(z)) : Prop :=
  let := Fintype.ofFinite E
  ∃ (K : Type u) (_ : Field K) (_ : Algebra E K) (_ : IsSepClosure E K)
    (_ : IsSepClosed K) (t : fiber (ξ E K ≫ x) ≅ fiber z),
    repointedFieldPointGaloisHom E K x z t
      (FiniteField.frobeniusAlgEquivOfAlgebraic E K) = g

/-- The union of the Frobenius classes of all finite-field-valued points.
It includes positive powers of the Frobenius of each closed point. -/
def fieldFrobeniusElements : Set π₁ᵉᵗ(z) :=
  {g | ∃ (F : Type u) (_ : Field F) (_ : Finite F) (y : Spec (.of F) ⟶ X),
    IsFieldFrobenius z y g}

/-- The class at each point is nonempty. -/
theorem exists_fieldFrobenius : ∃ g, IsFieldFrobenius z x g := by
  let K := SeparableClosure E
  let t := (nonempty_fiber_iso (ξ E K ≫ x) z).some
  let := Fintype.ofFinite E
  exact ⟨_, K, inferInstance, inferInstance, inferInstance, inferInstance, t, rfl⟩

namespace IsFieldFrobenius

variable {z x} {g : π₁ᵉᵗ(z)} (h : IsFieldFrobenius z x g)
include h

/-- Forgetting which point was chosen. -/
theorem mem : g ∈ fieldFrobeniusElements z :=
  ⟨E, inferInstance, inferInstance, x, h⟩

/-- The abelianized element is the canonical field-point Frobenius. -/
theorem abelian : TopologicalAbelianization.mk π₁ᵉᵗ(z) g = fieldPointFrobenius z x := by
  obtain ⟨K, _, _, _, _, t, rfl⟩ := h
  exact (fieldPointFrobenius_eq z x K t).symm

/-- Transport along a path preserves the chosen field-valued point. -/
theorem conjAut {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ X)
    (s : fiber z ≅ fiber y) : IsFieldFrobenius y x (s.conjAut g) := by
  obtain ⟨K, _, _, _, _, t, rfl⟩ := h
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, t ≪≫ s, ?_⟩
  let := Fintype.ofFinite E
  let a := fieldSourceAbsoluteGaloisHom E K x (FiniteField.frobeniusAlgEquivOfAlgebraic E K)
  change (t ≪≫ s).conjAut a = s.conjAut (t.conjAut a)
  rw [Iso.trans_conjAut]

/-- The set of representatives is stable under conjugation. -/
theorem conj (a : π₁ᵉᵗ(z)) : IsFieldFrobenius z x (a * g * a⁻¹) :=
  h.conjAut z a.asIso

/-- Mapping a field-valued point preserves its Frobenius representative. -/
theorem map (f : X ⟶ Y) :
    IsFieldFrobenius (z ≫ f) (x ≫ f) (fundamentalGroupHom f z g) := by
  obtain ⟨K, _, _, _, _, s, rfl⟩ := h
  obtain ⟨t, ht⟩ := exists_repointedFieldPointGaloisHom_pushforward
    E K Ω f x (x ≫ f) rfl z (z ≫ f) rfl s
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, t, ht _⟩

end IsFieldFrobenius

end AlgebraicGeometry.FiniteEtale
