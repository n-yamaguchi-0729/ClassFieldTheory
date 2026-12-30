/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CycleMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CoverTrivialization
import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralPoint

/-! # Interpolation of field values on an open or étale neighbourhood -/

@[expose] public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

local notation "A" z:max => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

/-- Two continuous homomorphisms into a discrete torsion group agree if
their field values agree on any nonempty open. -/
theorem eq_of_open_fieldClass [IsIntegral X] [Smooth p] [QuasiCompact p]
    (ψ : Classes p →+ T) (hψ : Continuous ψ) (U : X.Opens) (hu : (U : Set X).Nonempty)
    (he : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), Set.range x ⊆ U →
      φ (fieldClass p x) = ψ (fieldClass p x))
    (ht : IsAddTorsion T) (hφ : Continuous φ) :
    φ = ψ := by
  by_cases hd : 0 < topologicalKrullDim X
  · have h := range_le_of_open_points p ht (φ - ψ) (hφ.sub hψ) hd U hu ⊥ (by
      intro F _ _ x hx
      exact sub_eq_zero.mpr (he x hx))
    exact sub_eq_zero.mp (AddMonoidHom.ext fun a ↦ h (show (φ - ψ) a ∈ (φ - ψ).range from ⟨a, rfl⟩))
  · have : Subsingleton X := X.subsingleton_of_topologicalKrullDim_le_zero (le_of_not_gt hd)
    apply continuous_hom_ext p hφ hψ
    intro x
    have := p.finite_residueField_of_closed x
    rw [← fieldClass_fromSpecResidueField]
    exact he _ (fun a _ ↦ Subsingleton.elim hu.choose a ▸ hu.choose_spec)

variable [IsIntegral Y] (i : Y ⟶ X) {y : Spec (.of Ω) ⟶ Y}

/-- The interpolating character on a test scheme can be checked on points
over all finite fields. -/
def Matches (ψ : A y →+ T) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ Y),
    ψ (Additive.ofMul (fieldPointFrobenius y a)) = φ (fieldClass p (a ≫ i))

variable {p φ i}

omit [TopologicalSpace T] [DiscreteTopology T] in
theorem Matches.comp {ψ : A y →+ T} (h : Matches p φ i ψ)
    [IsIntegral Z] (g : Z ⟶ Y) (z : Spec (.of L) ⟶ Z) :
    Matches p φ (g ≫ i) (ψ.comp (abelianFundamentalGroupHom z g y).toMonoidHom.toAdditive) := by
  intro F _ _ a
  change ψ (Additive.ofMul (abelianFundamentalGroupHom z g y (fieldPointFrobenius z a))) = _
  rw [fieldPointFrobenius_map, h, Category.assoc]

variable (p φ) [QuasiCompact p]

include ht hφ in
/-- Every character trivialized on a connected cover of a smooth
test scheme admits interpolation on that scheme. -/
theorem exists_matches_of_lifts (q : Y ⟶ Spec (.of k)) [Smooth q] [QuasiCompact q]
    [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i]
    (hi : i ≫ p = q) (y : Spec (.of Ω) ⟶ Y)
    (hd : 0 < topologicalKrullDim Y) (W : FiniteEtale Y) [ConnectedSpace W.left]
    (h : ∀ {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ W.left),
      φ (fieldClass p (a ≫ W.hom ≫ i)) = 0) :
    ∃ ψ : A y →+ T, Continuous ψ ∧ Matches p φ i ψ := by
  obtain ⟨ψ, ⟨hc, he⟩, -⟩ := existsUnique_character_of_lifts q y W ht
    (φ.comp (mapClasses q p i hi)) (hφ.comp (continuous_mapClasses _ _ _ _)) hd
    (fun a ↦ by rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc, h])
  refine ⟨ψ, hc, ?_⟩
  intro F _ _ a
  rw [← reciprocity_fieldClass q y a, ← AddMonoidHom.comp_apply, he,
    AddMonoidHom.comp_apply, mapClasses_fieldClass]

include ht hφ in
/-- Agreement over an open determines all field values, including points
of the boundary. -/
theorem matches_of_open (q : Y ⟶ Spec (.of k)) [Smooth q] [QuasiCompact q] [IsSeparated q]
    (i : Y ⟶ X) [LocallyOfFiniteType i]
    (hi : i ≫ p = q) (ψ : A y →+ T) (hc : Continuous ψ) (U : Y.Opens)
    (hu : (U : Set Y).Nonempty)
    (he : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Y),
      Set.range x ⊆ U →
        ψ (Additive.ofMul (fieldPointFrobenius y x)) = φ (fieldClass p (x ≫ i))) :
    Matches p φ i ψ := by
  have h := eq_of_open_fieldClass q (ψ.comp (reciprocity q y))
    (φ.comp (mapClasses q p i hi)) (hφ.comp (continuous_mapClasses _ _ _ _)) U hu
    (by intros; rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mapClasses_fieldClass,
      reciprocity_fieldClass]; apply he; assumption) ht (hc.comp (continuous_reciprocity q y))
  intro F _ _ a
  rw [← reciprocity_fieldClass q y a, ← AddMonoidHom.comp_apply, h, AddMonoidHom.comp_apply,
    mapClasses_fieldClass]

end HigherDimensionalClassFieldTheory.Wiesend
