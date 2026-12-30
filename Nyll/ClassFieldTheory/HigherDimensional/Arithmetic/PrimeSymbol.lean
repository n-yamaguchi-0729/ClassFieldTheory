/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.MathlibFrobeniusHilbertComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerPlaces

/-! # Identifying field automorphisms from arithmetic congruences at an unramified prime -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open ClassFieldTheory GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open scoped nonZeroDivisors

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- An arithmetic congruence on the integers determines the finite norm-residue
symbol at the original one-place prime idèle. -/
theorem eq_prime_symbol (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) (hu : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (σ : Gal(L/K)) (hσ : (NumberField.RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt
      w.asIdeal) :
    σ = arithmeticGlobalNormResidueMonoidHom K L
      (IdeleGroup.toStandardClass K (IdeleGroup.finitePrimeIdele v)) := by
  rw [← arithmeticFinitePlacePrimeArtin_eq_arithmeticGlobalNormResidue,
    GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt v w hw hu]
  let τ := arithmeticFrobeniusAt (K := K) w
  have hτ : (NumberField.RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt w.asIdeal :=
    IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal
  have he := hσ.eq_of_isUnramifiedAt hτ w.asIdeal.primeCompl_le_nonZeroDivisors
  have h : σ.toRingHom = τ.toRingHom := by
    apply IsLocalization.ringHom_ext (𝓞 L)⁰
    exact RingHom.ext fun a => congrArg (fun f : 𝓞 L →ₐ[𝓞 K] 𝓞 L => (f a).val) he
  exact AlgEquiv.ext fun a => RingHom.congr_fun h a

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
