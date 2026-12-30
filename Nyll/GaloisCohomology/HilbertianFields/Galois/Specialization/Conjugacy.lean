/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.NormalEnvelope

/-! # Simultaneous conjugacy at a Hilbert point -/

public section

open Filter IntermediateField

namespace HilbertianFields

variable {F E G L : Type*} [Field F] [Field E] [Algebra F E] [Group G]
    [Field L] [Algebra F L] [FiniteDimensional F L]

/-- A family of automorphisms with no new algebraic invariants acts
transitively on the embeddings of every finite extension. -/
theorem exists_conjugate_of_fixed [CharZero F] [IsAlgClosed E]
    (ρ : G →* Gal(E/F))
    (hρ : ∀ b : E, IsSeparable F b → (∀ g, ρ g b = b) → b ∈ Set.range (algebraMap F E))
    (a b : L →ₐ[F] E) : ∃ g : G, ∀ t, ρ g (a t) = b t := by
  let M := normalClosure F L E
  have hM : IsNormalClosure F L M :=
    (inferInstance : Algebra.IsAlgebraic F L).isNormalClosure_normalClosure
      (fun _ ↦ IsAlgClosed.splits _)
  have : Normal F M := hM.normal
  have : IsGalois F M := ⟨⟩
  let i := (normalClosure.algHomEquiv F L E).symm a
  let j := (normalClosure.algHomEquiv F L E).symm b
  let : Algebra L M := i.toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun t ↦ (i.commutes t).symm
  let σ : Gal(M/F) := AlgEquiv.ofBijective (j.liftNormal M)
    (AlgHom.normal_bijective F M M _)
  obtain ⟨g, hg⟩ := surjective_restrictNormalHom_comp_of_fixed M ρ hρ σ
  change (ρ g).restrictNormal M = σ at hg
  refine ⟨g, fun t ↦ ?_⟩
  change ρ g (algebraMap M E (algebraMap L M t)) = algebraMap M E (j t)
  rw [← AlgEquiv.restrictNormal_commutes, hg]
  exact congrArg (algebraMap M E) (j.liftNormal_commutes M t)

variable {I ι K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero K] [IsAlgClosed Ω] {D : Ultrafilter I} {x : ι → Germ D.toFilter K}

/-- Two embeddings with the same generic parameters are conjugate
by actual coordinatewise Galois actions. -/
theorem IsHilbertPoint.exists_conjugate {aK : Algebra K (Germ D.toFilter K)}
    (hK : aK = germAlgebra) (hx : IsHilbertPoint K x)
    [CharZero F] [Algebra F (Germ D.toFilter Ω)]
    (e : F ≃+* adjoin K (Set.range x))
    (he : ∀ t : F, algebraMap F (Germ D.toFilter Ω) t = Germ.map (algebraMap K Ω) (e t).val)
    (a b : L →ₐ[F] Germ D.toFilter Ω) :
    ∃ σ : I → Gal(Ω/K), ∀ t, germAction D σ (a t) = b t := by
  subst aK
  have : CharZero (Germ D.toFilter Ω) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsSepClosed (Germ D.toFilter Ω) := isSepClosed_germ D
  obtain ⟨ρ, hρ, hfix⟩ := hx.exists_germ_action (Ω := Ω) e he
  obtain ⟨σ, hσ⟩ := exists_conjugate_of_fixed ρ hfix a b
  exact ⟨σ, fun t ↦ (hρ _ _).symm.trans (hσ t)⟩

end HilbertianFields
