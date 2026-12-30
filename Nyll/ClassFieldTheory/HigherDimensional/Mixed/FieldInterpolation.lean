/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CoverCharacter

/-! # Interpolation on regular arithmetic test schemes -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)

local notation "A" z:max => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

include hφ in
/-- Two continuous homomorphisms into a discrete group agree if
their field values agree on any nonempty open. -/
theorem eq_of_open_fieldClass [IsIntegral X] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))
    (ψ : Classes p →+ T) (hψ : Continuous ψ) (U : X.Opens) (hu : genericPoint X ∈ U)
    (he : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), Set.range x ⊆ U →
      φ (fieldClass p x) = ψ (fieldClass p x)) :
    φ = ψ := by
  have h := range_le_of_open_points p hr (φ - ψ) (hφ.sub hψ) U hu ⊥ (by
    intro F _ _ x hx
    exact sub_eq_zero.mpr (he x hx))
  exact sub_eq_zero.mp (AddMonoidHom.ext fun a ↦ h (show (φ - ψ) a ∈ (φ - ψ).range from ⟨a, rfl⟩))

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

variable (p φ)

include hφ in
/-- Every character trivialized on a connected cover of a regular affine
test scheme admits interpolation on that scheme. -/
theorem exists_matches_of_lifts (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [IsDominant q] [QuasiCompact q]
    [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i]
    (hr : ∀ x : closedPoints Y, IsRegularLocalRing (Y.presheaf.stalk x.val)) (y : Spec (.of Ω) ⟶ Y)
    [IsAffine Y] [IsNormal Y] (W : FiniteEtale Y) [ConnectedSpace W.left]
    (h : ∀ {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ W.left),
      φ (fieldClass p (a ≫ W.hom ≫ i)) = 0) :
    ∃ ψ : A y →+ T, Continuous ψ ∧ Matches p φ i ψ := by
  obtain ⟨ψ, ⟨hc, he⟩, -⟩ := existsUnique_character_of_lifts q hr y W
    (φ.comp (mapClasses q p i)) (hφ.comp (continuous_mapClasses _ _ _))
    (fun a ↦ by rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc, h])
  refine ⟨ψ, hc, ?_⟩
  intro F _ _ a
  rw [← reciprocity_fieldClass q y a, ← AddMonoidHom.comp_apply, he,
    AddMonoidHom.comp_apply, mapClasses_fieldClass]

include hφ in
/-- Agreement over an open determines all field values, including points
of the boundary. -/
theorem matches_of_open (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [IsDominant q] [QuasiCompact q] [IsSeparated q]
    (i : Y ⟶ X) [LocallyOfFiniteType i]
    (hr : ∀ x : closedPoints Y, IsRegularLocalRing (Y.presheaf.stalk x.val))
    (ψ : A y →+ T) (hc : Continuous ψ) (U : Y.Opens)
    (hu : genericPoint Y ∈ U)
    (he : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Y),
      Set.range x ⊆ U →
        ψ (Additive.ofMul (fieldPointFrobenius y x)) = φ (fieldClass p (x ≫ i))) :
    Matches p φ i ψ := by
  have h := eq_of_open_fieldClass q (ψ.comp (reciprocity q y))
    (hc.comp (continuous_reciprocity q y)) hr
    (φ.comp (mapClasses q p i)) (hφ.comp (continuous_mapClasses _ _ _)) U hu
    (by intros; rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mapClasses_fieldClass,
      reciprocity_fieldClass]; apply he; assumption)
  intro F _ _ a
  rw [← reciprocity_fieldClass q y a, ← AddMonoidHom.comp_apply, h, AddMonoidHom.comp_apply,
    mapClasses_fieldClass]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
