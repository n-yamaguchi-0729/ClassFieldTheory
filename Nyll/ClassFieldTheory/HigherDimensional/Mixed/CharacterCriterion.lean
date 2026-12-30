/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Interpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ReciprocityDensity
public import Nyll.ProCGroups.Abelian.PrimaryOpen
public import Nyll.ProCGroups.Abelian.CorrespondenceExtension

/-! # The open subgroup correspondence in terms of discrete characters -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p] [IsDominant p] [QuasiCompact p]
    [IsSeparated p] {z : Spec (.of Ω) ⟶ X}
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    {φ : Classes p →+ T}

local notation "A" y:max => Additive (TopologicalAbelianization π₁ᵉᵗ(y))

/-- Interpolation on all field-valued points gives the unique extension of
the original character across reciprocity. -/
theorem Interpolates.extension (h : Interpolates p φ (𝟙 X)) (hφ : Continuous φ)
    (z : Spec (.of Ω) ⟶ X) :
    ∃! ψ : A z →+ T, Continuous ψ ∧ ψ.comp (reciprocity p z) = φ := by
  obtain ⟨ψ, hc, he⟩ := h Ω z
  have he' : ψ.comp (reciprocity p z) = φ := by
    refine continuous_hom_ext p (hc.comp (continuous_reciprocity p z)) hφ ?_
    intro x
    have := p.arithmetic_finite_residueField x
    rw [← fieldClass_fromSpecResidueField, AddMonoidHom.comp_apply, reciprocity_fieldClass,
      he, Category.comp_id]
  refine ⟨ψ, ⟨hc, he'⟩, ?_⟩
  rintro f ⟨hf, hf'⟩
  exact DFunLike.coe_injective ((dense_reciprocity p z).equalizer hf hc
    (congrArg DFunLike.coe (hf'.trans he'.symm)))

omit [IsNormal X] [IsDominant p] in
theorem ArithmeticSequence.interpolates (h : ArithmeticSequence p z)
    (φ : Classes p →+ T) (hφ : Continuous φ) : Interpolates p φ (𝟙 X) := by
  obtain ⟨ψ, ⟨hc, he⟩, _⟩ := h.extension φ hφ
  have hh : Matches p φ (𝟙 X) ψ := by
    intro F _ _ x
    rw [Category.comp_id, ← reciprocity_fieldClass p z, ← AddMonoidHom.comp_apply, he]
  exact hh.interpolates hc

local notation "T₀" => AddCircle (1 : ℚ)

variable (p z)

/-- An open image for every open subgroup gives surjectivity by density.
This condition is stable under composition with open homomorphisms. -/
@[expose] def OpenImage : Prop :=
  ∀ H : OpenAddSubgroup (Classes p),
    IsOpen (H.toAddSubgroup.map (reciprocity p z) : Set (A z))

omit [IsNormal X] [IsDominant p] in
theorem ArithmeticSequence.openImage (h : ArithmeticSequence p z) : OpenImage p z :=
  fun H ↦ h.isOpenMap _ H.isOpen

/-- Open images and interpolation of primary characters suffice for
the arithmetic reciprocity sequence, including the quotient topology. -/
theorem arithmeticSequence_of_primary (ho : OpenImage p z)
    (he : ∀ (ℓ : ℕ), ℓ.Prime → ∀ χ : Classes p →+ T₀, IsPrimaryCharacter ℓ χ →
      @Continuous (Classes p) T₀ _ ⊥ χ →
      letI : TopologicalSpace T₀ := ⊥
      Interpolates p χ (𝟙 X)) :
    ArithmeticSequence p z := by
  have : CompactSpace (A z) := inferInstanceAs (CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  have hd := dense_reciprocity p z
  apply ArithmeticSequence.of_correspondence
  · have ht : IsOpen ((reciprocity p z).range : Set (A z)) := by
      rw [← AddSubgroup.map_top]
      exact ho ⊤
    have hc := (reciprocity p z).range.isClosed_of_isOpen ht
    intro b
    exact (closure_minimal (show Set.range (reciprocity p z) ⊆ _ from Set.Subset.rfl) hc)
      (hd b)
  intro H
  apply corresponds_of_primary _ _ hd H.isOpen
  · exact AddSubgroup.isOpen_mono (AddSubgroup.le_topologicalClosure _) (ho H)
  intro ℓ hℓ χ hχ hc
  let : TopologicalSpace T₀ := ⊥
  have : DiscreteTopology T₀ := ⟨rfl⟩
  exact ((he ℓ hℓ χ hχ hc).extension hc z).exists

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
