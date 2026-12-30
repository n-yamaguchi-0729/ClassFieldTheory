/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.GenericParameters
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.Conjugacy

/-! # Galois conjugacy of all branches above independent parameters -/

public section

open Filter IntermediateField

namespace HilbertianFields

variable {I B Ω : Type*} [CommRing B] [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
    [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {D : Ultrafilter I}
    {n : ℕ} {x : Fin n → Germ D.toFilter ℚ}

private theorem parameter_equiv {L : Type*} [Field L] [CharZero L] {y : Fin n → L}
    (hy : AlgebraicIndependent ℚ y) (hx : AlgebraicIndependent ℚ x) (i : Fin n) :
    let e := hy.aevalEquivField.symm.trans hx.aevalEquivField
    (e ⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩).val = x i := by
  let p :=
    algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) (MvPolynomial.X i)
  have hp : hy.aevalEquivField p = ⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩ := by
    apply Subtype.ext
    exact (hy.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)
  dsimp only [AlgEquiv.trans_apply]
  rw [← hp, AlgEquiv.symm_apply_apply]
  exact (hx.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)

private theorem independent_image {A E : Type*} [Field A] [Field E] [Algebra ℚ A]
    [CharZero E] {z : Fin n → A} (hz : AlgebraicIndependent ℚ z) (i : A →+* E) :
    AlgebraicIndependent ℚ (i ∘ z) := by
  have he : i.comp (algebraMap ℚ A) = algebraMap ℚ E := Subsingleton.elim _ _
  let j : A →ₐ[ℚ] E := { i with commutes' := fun t ↦ DFunLike.congr_fun he t }
  exact hz.map' (f := j) j.injective

private noncomputable def coeffMap (K E : Type*) [Field K] [Field E] [Algebra K E]
    (D : Ultrafilter I) : Germ D.toFilter K →+* Germ D.toFilter E :=
  (germMap (K := K) (E := E) D).toRingHom

/-- The parameter field acts on the fraction field and on the target
germs. After fixing those parameters all embeddings form one orbit. -/
theorem IsHilbertPoint.conjugate_maps (hx : IsHilbertPoint ℚ x)
    (y : Fin n → B) (hn : Algebra.trdeg ℤ B ≤ n)
    (a b : B →+* Germ D.toFilter Ω)
    (ha : a ∘ y = germMap D ∘ x) (hb : b ∘ y = germMap D ∘ x) :
    ∃ σ : I → Gal(Ω/ℚ), ∀ t, germAction D σ (a t) = b t := by
  let L := FractionRing B
  let z := algebraMap B L ∘ y
  let F := adjoin ℚ (Set.range z)
  let u := coeffMap ℚ Ω D
  have : CharZero (Germ D.toFilter Ω) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have hi (f : B →+* Germ D.toFilter Ω) (hf : f ∘ y = u ∘ x) :
      AlgebraicIndependent ℚ (f ∘ y) := by
    rw [hf]
    exact independent_image hx.independent u
  have hz : IsTranscendenceBasis ℚ z := fraction_basis_of_independent y hn a (hi a ha)
  let e : F ≃ₐ[ℚ] adjoin ℚ (Set.range x) :=
    hz.1.aevalEquivField.symm.trans hx.independent.aevalEquivField
  let φ := u.comp ((adjoin ℚ (Set.range x)).val.toRingHom.comp e.toRingEquiv.toRingHom)
  let : Algebra F (Germ D.toFilter Ω) := φ.toAlgebra
  have : Algebra.IsAlgebraic F L := hz.isAlgebraic_field
  have := @IsScalarTower.of_algebraMap_eq' ℤ ℚ L _ _ _ _ _ _ (RingHom.ext_int _ _)
  have : Algebra.EssFiniteType ℚ L := Algebra.EssFiniteType.of_comp ℤ ℚ L
  have : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp ℚ F L
  have : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have lift (f : B →+* Germ D.toFilter Ω) (hf : f ∘ y = u ∘ x) :
      ∃ g : L →ₐ[F] Germ D.toFilter Ω, ∀ t, g (algebraMap B L t) = f t := by
    have h := injective_of_independent y hn f (hi f hf)
    let g : L →+* Germ D.toFilter Ω := IsFractionRing.lift h
    have hg (t : B) : g (algebraMap B L t) = f t := IsFractionRing.lift_algebraMap h t
    have he : (g.comp (algebraMap F L)).toRatAlgHom = φ.toRatAlgHom := by
      apply adjoin_algHom_ext ℚ
      rintro _ ⟨i, rfl⟩
      change g (algebraMap B L (y i)) =
        u (e ⟨z i, subset_adjoin _ _ (Set.mem_range_self i)⟩).val
      rw [hg, show f (y i) = u (x i) from congrFun hf i]
      exact congrArg u (parameter_equiv hz.1 hx.independent i).symm
    exact ⟨{ g with commutes' := fun r ↦ DFunLike.congr_fun he r }, hg⟩
  obtain ⟨v, hv⟩ := lift a ha
  obtain ⟨w, hw⟩ := lift b hb
  have he (r : F) : algebraMap F (Germ D.toFilter Ω) r = germMap D (e r).val := rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  obtain ⟨σ, hσ⟩ := IsHilbertPoint.exists_conjugate (F := ↥F) (L := L) (Ω := Ω)
    (K := ℚ) (D := D) (x := x) (aK := DivisionRing.toRatAlgebra) (Subsingleton.elim _ _)
    hx e.toRingEquiv he v w
  exact ⟨σ, fun t ↦ by rw [← hv, ← hw, hσ]⟩

end HilbertianFields
