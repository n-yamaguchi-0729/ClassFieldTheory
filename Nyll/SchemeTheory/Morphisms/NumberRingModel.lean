/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteIntegerRing
public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! # Identification of a finite integral normal arithmetic model with a number ring -/

public section

universe u

open CategoryTheory TopologicalSpace
open scoped NumberField

namespace AlgebraicGeometry

theorem arithmetic_prime_eq_bot (y : PrimeSpectrum (ULift.{u} ℤ))
    (hn : ¬ IsClosed ({y} : Set (PrimeSpectrum (ULift.{u} ℤ)))) : y.asIdeal = ⊥ := by
  have : Ring.KrullDimLE 1 (ULift.{u} ℤ) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_eq_of_ringEquiv ULift.ringEquiv]
    exact Ring.krullDimLE_iff.1 inferInstance
  by_contra he
  exact hn ((PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr
    (y.isPrime.isMaximal_of_ne_bot he))

theorem charZero_of_nonclosed_integer_image {A : CommRingCat.{u}}
    (φ : .of (ULift.{u} ℤ) ⟶ A) (x : PrimeSpectrum A)
    (hn : ¬ IsClosed ({Spec.map φ x} : Set (Spec (.of (ULift.{u} ℤ))))) : CharZero A := by
  have he := arithmetic_prime_eq_bot (PrimeSpectrum.comap φ.hom x) hn
  have : CharZero (ULift.{u} ℤ) :=
    charZero_of_injective_ringHom (f := (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
      ULift.ringEquiv.symm.injective
  apply charZero_of_injective_ringHom (f := φ.hom)
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_bot_iff.mp
  rw [← he]
  intro a ha
  change φ.hom a ∈ x.asIdeal
  rw [RingHom.mem_ker.mp ha]
  exact Ideal.zero_mem _

theorem finite_int_of_finite_spec {A : CommRingCat.{u}}
    (φ : .of (ULift.{u} ℤ) ⟶ A) [IsFinite (Spec.map φ)] :
    Module.Finite ℤ A := by
  have hz : (algebraMap ℤ (ULift.{u} ℤ)).Finite :=
    RingHom.Finite.of_surjective _ (fun y ↦ ⟨y.down, by
        ext
        simp only [algebraMap_int_eq, eq_intCast, ULift.down_intCast, Int.cast_eq]⟩)
  have he := ((IsFinite.SpecMap_iff φ).mp inferInstance).comp hz
  rw [show φ.hom.comp (algebraMap ℤ (ULift.{u} ℤ)) = algebraMap ℤ A from
    Subsingleton.elim _ _] at he
  exact RingHom.finite_algebraMap.mp he

/-- A finite normal integral model dominating the generic point of the
integer base is the spectrum of the full ring of integers. -/
theorem exists_numberRing_iso {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsFinite p] (x : X)
    (hn : ¬ IsClosed ({p x} : Set (Spec (.of (ULift.{u} ℤ))))) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K), Nonempty (X ≅ Spec (.of (𝓞 K))) := by
  have : IsAffine X := isAffine_of_isAffineHom p
  let A := Γ(X, ⊤)
  obtain ⟨φ, he : Spec.map φ = X.isoSpec.inv ≫ p⟩ :=
    Spec.homEquiv.symm.surjective (X.isoSpec.inv ≫ p)
  have hf : IsFinite (Spec.map φ) := by rw [he]; infer_instance
  have : CharZero A := by
    apply charZero_of_nonclosed_integer_image φ (X.isoSpec.hom x)
    rw [he, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    exact hn
  have : Module.Finite ℤ A := finite_int_of_finite_spec φ
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have : IsDomain A := IsIntegral.component_integral ⊤
  have : IsIntegrallyClosed A :=
    (isNormal_iff_forall_affineOpen_normal X).mp inferInstance
      ⟨⊤, isAffineOpen_top X⟩ inferInstance
  exact ⟨FractionRing A, inferInstance, numberField_fractionRing_of_finite_int A,
    ⟨X.isoSpec ≪≫ (Scheme.Spec.mapIso (finiteIntegerRingEquiv A).toCommRingCatIso.op).symm⟩⟩

end AlgebraicGeometry
