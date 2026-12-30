/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.ArithmeticFibre
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # Injectivity of specializations at independent parameters -/

public section

open Filter IntermediateField

namespace HilbertianFields

variable {B E : Type*} [CommRing B] [IsDomain B] [Field E] [CharZero E]
    {n : ℕ} (x : Fin n → B) (hn : Algebra.trdeg ℤ B ≤ n)

include hn

/-- A specialization into a field is injective if the images of a full
set of parameters remain algebraically independent. -/
theorem injective_of_independent (φ : B →+* E)
    (h : AlgebraicIndependent ℚ (φ ∘ x)) : Function.Injective φ := by
  have : IsScalarTower ℤ ℚ E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let f := φ.toIntAlgHom
  have hf : AlgebraicIndependent ℤ (f ∘ x) :=
    h.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hx := AlgebraicIndependent.of_comp f hf
  have hb : IsTranscendenceBasis ℤ x :=
    hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hn)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨r, hr, b, hb⟩ := (hb.isAlgebraic.isAlgebraic a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hne)
  obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective r
  rw [hx.algebraMap_aevalEquiv] at hb
  have he : MvPolynomial.aeval (R := ℤ) (f ∘ x) = f.comp (MvPolynomial.aeval x) := by
    ext; simp only [MvPolynomial.aeval_X, Function.comp_apply, AlgHom.coe_comp]
  have hp : p = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hf)
    rw [map_zero, he, AlgHom.comp_apply, hb, map_mul, show f a = 0 from ha, zero_mul]
  exact hr (by rw [hp, map_zero])

/-- The parameters also give a transcendence basis of the fraction field
over the rationals. -/
theorem fraction_basis_of_independent (φ : B →+* E)
    (h : AlgebraicIndependent ℚ (φ ∘ x)) [CharZero B] :
    IsTranscendenceBasis ℚ (algebraMap B (FractionRing B) ∘ x) := by
  let L := FractionRing B
  have := @IsScalarTower.of_algebraMap_eq' ℤ ℚ L _ _ _ _ _ _ (RingHom.ext_int _ _)
  let a : L →+* E := IsFractionRing.lift (injective_of_independent x hn φ h)
  have hx : AlgebraicIndependent ℚ (algebraMap B L ∘ x) := by
    apply AlgebraicIndependent.of_comp a.toRatAlgHom
    have he : a.toRatAlgHom ∘ (algebraMap B L ∘ x) = φ ∘ x :=
      funext fun _ ↦
        IsFractionRing.lift_algebraMap (injective_of_independent x hn φ h) _
    rwa [he]
  have : Algebra.IsAlgebraic B L := IsLocalization.isAlgebraic L (nonZeroDivisors B)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have ht : Algebra.trdeg ℚ L = Algebra.trdeg ℤ B := by
    have h₁ := lift_trdeg_add_eq ℤ ℚ L
    rw [trdeg_eq_zero (R := ℤ) (A := ℚ), Cardinal.lift_zero, zero_add] at h₁
    have h₂ : Algebra.trdeg ℤ B + Algebra.trdeg B L = Algebra.trdeg ℤ L :=
      trdeg_add_eq ℤ B
    rw [trdeg_eq_zero (R := B) (A := L), add_zero] at h₂
    exact (Cardinal.lift_injective h₁).trans h₂.symm
  apply hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite
  simpa [ht] using hn

end HilbertianFields
