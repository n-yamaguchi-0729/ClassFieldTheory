module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.NarrowRayClassModulus
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsBigHilbertClassField
public import Nyll.ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldMathlibArtin
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Narrow

/-!
# Artin isomorphism for the big Hilbert class field

The narrow ideal class group is isomorphic to the Galois group of the big
Hilbert class field.  The displayed compatibility with arithmetic Frobenius
fixes the Artin normalization of the isomorphism.
-/

public section

open scoped NumberField

noncomputable section

universe u

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- The narrow class group acts through the Frobenius-normalized Artin
isomorphism on a big Hilbert class field. -/
theorem bigHilbertClassField_artinEquiv
    (K : Type u) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    ∃ artin : RayClassGroup (narrowRayClassModulus K) ≃*
        (E ≃ₐ[K] E),
      ∀ (v : HeightOneSpectrum (𝓞 K))
        (w : HeightOneSpectrum (𝓞 E)),
        w.asIdeal.LiesOver v.asIdeal →
          artin (narrowRayClassOfFinitePrime v) =
            arithmeticFrobeniusAt (K := K) w := by
  let g :=
    (open GlobalClassFieldComparison in
      arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_of_isBig E hE)
  let artin : RayClassGroup (narrowRayClassModulus K) ≃* (E ≃ₐ[K] E) :=
    (GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup K).trans g.symm
  refine ⟨artin, ?_⟩
  intro v w hw
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    IsUnramifiedAtFinitePlaces.atPrime hE.1 w
  apply g.injective
  calc
    g (artin (narrowRayClassOfFinitePrime v)) =
        QuotientGroup.mk' (RayClass.narrowDenominator (K := K))
          (IdeleGroup.finitePrimeIdele v) := by
      rw [show g (artin (narrowRayClassOfFinitePrime v)) =
          GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup K
            (narrowRayClassOfFinitePrime v) from by
        simp only [artin, MulEquiv.trans_apply, g.apply_symm_apply]]
      exact GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup_prime v
    _ = g (arithmeticFrobeniusAt (K := K) w) := by
      rw [← GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := E) v w hw hunram]
      exact ((open GlobalClassFieldComparison in
        arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_prime E hE v)).symm

end ClassFieldTheory
