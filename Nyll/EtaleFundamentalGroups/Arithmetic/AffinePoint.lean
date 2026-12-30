/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Arithmetic.HilbertPoint
public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Hilbert specialization on affine arithmetic schemes -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace EtaleFundamentalGroups

variable {X Y : Scheme.{u}} [IsIntegral X] [IsAffine X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsDominant p]

include p

omit [IsIntegral X] in
theorem arithmetic_section_domain :
    CharZero Γ(X, ⊤) ∧ Algebra.FiniteType ℤ Γ(X, ⊤) := by
  obtain ⟨φ, he : Spec.map φ = _⟩ :=
    Spec.homEquiv.symm.surjective (X.isoSpec.inv ≫ p)
  have h : LocallyOfFiniteType (Spec.map φ) := he.symm ▸ inferInstanceAs
    (LocallyOfFiniteType (X.isoSpec.inv ≫ p))
  have hd : IsDominant (Spec.map φ) := by rw [he]; infer_instance
  have hin : RingHom.ker φ.hom ≤ nilradical _ :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mp (Spec.map φ).denseRange
  rw [nilradical_eq_zero, Ideal.zero_eq_bot] at hin
  have hj := (RingHom.injective_iff_ker_eq_bot _).mpr (le_bot_iff.mp hin)
  have hφ : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp h
  have hz : RingHom.FiniteType (algebraMap ℤ (ULift.{u} ℤ)) :=
    RingHom.FiniteType.of_surjective _ (fun y ↦ ⟨y.down, by
        ext
        simp only [algebraMap_int_eq, eq_intCast, ULift.down_intCast, Int.cast_eq]⟩)
  have hc := hφ.comp hz
  rw [show φ.hom.comp (algebraMap ℤ (ULift.{u} ℤ)) =
    algebraMap ℤ Γ(X, ⊤) from Subsingleton.elim _ _] at hc
  have : CharZero (ULift.{u} ℤ) :=
    charZero_of_injective_ringHom (f := (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
      (ULift.ringEquiv (R := ℤ)).symm.injective
  exact ⟨charZero_of_injective_ringHom hj, RingHom.finiteType_algebraMap.mp hc⟩

/-- A single algebraic geometric point whose conjugates include every
translate under the given finite family of deck transformations. -/
theorem exists_inert_affine_point [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois ℚ Ω]
    {G : Type*} [Finite G] (g : G → (Y ≅ Y)) (hg : ∀ σ, (g σ).hom ≫ f = f) :
    ∃ v : Spec (.of Ω) ⟶ Y, ∀ σ, ∃ τ : Gal(Ω/ℚ),
      v ≫ (g σ).hom = Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ v := by
  obtain ⟨_, _⟩ := arithmetic_section_domain p
  have : IsAffine Y := isAffine_of_isAffineHom f
  have : IsSchemeTheoreticallyDominant f :=
    (isSchemeTheoreticallyDominant_iff_isDominant f).mpr inferInstance
  let : Algebra Γ(X, ⊤) Γ(Y, ⊤) := f.appTop.hom.toAlgebra
  have : Module.Finite Γ(X, ⊤) Γ(Y, ⊤) := f.finite_appTop
  have : FaithfulSMul Γ(X, ⊤) Γ(Y, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.app_injective ⊤)
  let a (σ : G) : Γ(Y, ⊤) ≃ₐ[Γ(X, ⊤)] Γ(Y, ⊤) :=
    AlgEquiv.ofCommutes (Scheme.Γ.mapIso (g σ).op).commRingCatIsoToRingEquiv fun r ↦
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (g σ).hom f) r).symm.trans
        (congrArg (fun i : Y ⟶ X ↦ i.appTop r) (hg σ))
  obtain ⟨φ, h⟩ := exists_hilbert_point Ω a
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ Y.isoSpec.inv, fun σ ↦ ?_⟩
  obtain ⟨τ, ht⟩ := h σ
  refine ⟨τ, ?_⟩
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
    ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (ht r).symm)

end EtaleFundamentalGroups
