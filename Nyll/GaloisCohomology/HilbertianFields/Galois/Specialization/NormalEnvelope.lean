/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.GenericRestriction
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.RationalAction
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.GermClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Realizing all automorphisms after Hilbert specialization -/

public section

open Filter

namespace HilbertianFields

open IntermediateField

variable {F E G : Type*} [Field F] [Field E] [Algebra F E] [Group G]

/-- A fixed-field condition on the ambient action gives a simultaneous
realization for an arbitrary finite extension, by passing to its normal closure. -/
theorem exists_lift_of_fixed [CharZero F] [IsAlgClosed E]
    (L : Type*) [Field L] [Algebra F L] [FiniteDimensional F L]
    (ρ : G →* Gal(E/F))
    (hρ : ∀ b : E, IsSeparable F b → (∀ g, ρ g b = b) → b ∈ Set.range (algebraMap F E)) :
    ∃ b : L →ₐ[F] E, ∀ σ : Gal(L/F), ∃ g, ∀ x, ρ g (b x) = b (σ x) := by
  let A := AlgebraicClosure F
  let a : L →ₐ[F] A := IsAlgClosed.lift
  let : Algebra L A := a.toAlgebra
  have : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq fun x ↦ (a.commutes x).symm
  let M := normalClosure F L A
  have : IsGalois F M := ⟨⟩
  let f : M →ₐ[F] E := IsAlgClosed.lift
  let : Algebra M E := f.toAlgebra
  have : IsScalarTower F M E := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  refine ⟨f.comp (IsScalarTower.toAlgHom F L M), fun σ ↦ ?_⟩
  obtain ⟨g, hg⟩ := surjective_restrictNormalHom_comp_of_fixed M ρ hρ (σ.liftNormal M)
  change (ρ g).restrictNormal M = σ.liftNormal M at hg
  refine ⟨g, fun x ↦ ?_⟩
  change ρ g (algebraMap M E (algebraMap L M x)) = algebraMap M E (algebraMap L M (σ x))
  rw [← AlgEquiv.restrictNormal_commutes, hg, AlgEquiv.liftNormal_commutes]

variable {I ι K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero K] [IsAlgClosed Ω] {D : Ultrafilter I} {x : ι → Germ D.toFilter K}

/-- A Hilbert point realizes every automorphism of every finite extension
of its parameter field by coordinatewise automorphisms of the algebraic closure. -/
theorem IsHilbertPoint.exists_equivariant_embedding (hx : IsHilbertPoint K x)
    (e : F ≃+* adjoin K (Set.range x)) (L : Type*) [Field L] [Algebra F L]
    [FiniteDimensional F L] :
    ∃ b : L →+* Germ D.toFilter Ω, ∀ σ : Gal(L/F), ∃ τ : I → Gal(Ω/K),
      ∀ t, germAction D τ (b t) = b (σ t) := by
  let : Algebra F (Germ D.toFilter Ω) :=
    ((germMap (K := K) (E := Ω) D).toRingHom.comp
      ((adjoin K (Set.range x)).val.toRingHom.comp e.toRingHom)).toAlgebra
  have : CharZero (adjoin K (Set.range x)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero F := e.toRingHom.charZero
  have : CharZero (Germ D.toFilter Ω) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsSepClosed (Germ D.toFilter Ω) := isSepClosed_germ D
  obtain ⟨ρ, hρ, hfix⟩ := hx.exists_germ_action (Ω := Ω) e (fun _ ↦ rfl)
  obtain ⟨b, hb⟩ := exists_lift_of_fixed L ρ hfix
  refine ⟨b.toRingHom, fun σ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := hb σ
  exact ⟨τ, fun t ↦ (hρ _ _).symm.trans (hτ t)⟩

end HilbertianFields
