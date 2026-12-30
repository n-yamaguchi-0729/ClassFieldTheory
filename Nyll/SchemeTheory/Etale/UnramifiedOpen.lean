/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Unramified.Locus

/-! # Formal unramifiedness on an open of an affine scheme -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeTheory

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    {X : Scheme.{u}} (i : X ⟶ Spec (.of B)) [IsOpenImmersion i]

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation:max "D" r:arg => Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away r)))

private theorem formallyUnramified_basicOpen (r : B) :
    FormallyUnramified (D r ≫ g) ↔
      ↑(PrimeSpectrum.basicOpen r) ⊆ Algebra.unramifiedLocus A B := by
  have he : D r ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (IsScalarTower.algebraMap_eq A B (Localization.Away r)).symm)
  rw [he, HasRingHomProperty.Spec_iff (P := @FormallyUnramified.{u}),
    Algebra.basicOpen_subset_unramifiedLocus_iff]
  exact RingHom.formallyUnramified_algebraMap

/-- A restriction is formally unramified precisely on the ordinary
algebraic unramified locus, with no finiteness hypothesis on the algebra. -/
theorem formallyUnramified_open_iff :
    FormallyUnramified (i ≫ g) ↔ Set.range i ⊆ Algebra.unramifiedLocus A B := by
  have hbasic (x : X) : ∃ r : B, i x ∈ Set.range (D r) ∧ Set.range (D r) ⊆ Set.range i := by
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, h, hr⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
        (show i x ∈ Set.range i from ⟨x, rfl⟩) i.isOpenEmbedding.isOpen_range
    refine ⟨r, ?_⟩
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r))) ∧
      Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r))) ⊆ _
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact ⟨h, hr⟩
  choose r hx hr using hbasic
  let v (x : X) := IsOpenImmersion.lift i (D (r x)) (hr x)
  have hv (x : X) : v x ≫ i = D (r x) := IsOpenImmersion.lift_fac _ _ _
  have hlocal (x : X) : FormallyUnramified (v x ≫ i ≫ g) ↔
      Set.range (D (r x)) ⊆ Algebra.unramifiedLocus A B := by
    rw [← Category.assoc, hv, formallyUnramified_basicOpen]
    exact iff_of_eq (congrArg (· ⊆ Algebra.unramifiedLocus A B)
      (PrimeSpectrum.localization_away_comap_range (Localization.Away (r x)) (r x)).symm)
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact (hlocal x).mp (HasRingHomProperty.comp_of_isOpenImmersion
      @FormallyUnramified (v x) _ h) (hx x)
  · intro h
    let 𝒰 : X.OpenCover :=
      { I₀ := X
        X := fun x => Spec (.of (Localization.Away (r x)))
        f := v
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun x => ⟨x, ?_⟩, fun x => by dsimp [v]; infer_instance⟩
          obtain ⟨y, hy⟩ := hx x
          refine ⟨y, i.isOpenEmbedding.injective ?_⟩
          rw [← Scheme.Hom.comp_apply, hv]
          exact hy }
    have : ∀ x, IsAffine (𝒰.X x) := fun _ => isAffine_Spec _
    refine HasRingHomProperty.of_source_openCover (P := @FormallyUnramified) 𝒰 ?_
    intro x
    exact HasRingHomProperty.appTop @FormallyUnramified _ ((hlocal x).mpr ((hr x).trans h))

end SchemeTheory
