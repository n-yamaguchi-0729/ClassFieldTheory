/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.ArithmeticFibre
public import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite

/-! # Inert points of finite covers of affine arithmetic schemes -/

public section

open scoped TensorProduct

namespace EtaleFundamentalGroups

variable {A B G : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

omit [Module.Finite A B] [FaithfulSMul A B] in
/-- Extend a deck transformation on sections, retaining the specified
inclusion of the base function field. -/
theorem exists_fraction_lift [Algebra (FractionRing A) (FractionRing B)]
    [IsScalarTower A (FractionRing A) (FractionRing B)] (g : B ≃ₐ[A] B) :
    ∃ σ : Gal(FractionRing B/FractionRing A), ∀ t,
      σ (algebraMap B (FractionRing B) t) = algebraMap B (FractionRing B) (g t) := by
  let e : FractionRing B ≃+* FractionRing B :=
    IsFractionRing.ringEquivOfRingEquiv g.toRingEquiv
  have he (t : B) : e (algebraMap B (FractionRing B) t) = algebraMap B (FractionRing B) (g t) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap g.toRingEquiv t
  have h : e.toRingHom.comp (algebraMap (FractionRing A) (FractionRing B)) =
      algebraMap (FractionRing A) (FractionRing B) := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B (FractionRing B)]
    exact (he _).trans (congrArg (algebraMap B (FractionRing B)) (g.commutes x))
  exact ⟨AlgEquiv.ofCommutes e (fun x ↦ DFunLike.congr_fun h x), he⟩

/-- Over a finite type domain in characteristic zero, every finite family
of automorphisms of the cover is realized on one algebraic point. -/
theorem exists_hilbert_point [CharZero A] [Algebra.FiniteType ℤ A]
    (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois ℚ Ω]
    [Finite G] (g : G → (B ≃ₐ[A] B)) :
    ∃ f : B →+* Ω, ∀ σ, ∃ τ : Gal(Ω/ℚ), ∀ t, τ (f t) = f (g σ t) := by
  have := @IsScalarTower.of_algebraMap_eq' ℤ ℚ (FractionRing A) _ _ _ _ _ _
    (RingHom.ext_int _ _)
  have : Algebra.EssFiniteType ℚ (FractionRing A) :=
    Algebra.EssFiniteType.of_comp ℤ ℚ (FractionRing A)
  have : Algebra.FiniteType ℤ B :=
    Algebra.FiniteType.trans (S := A) inferInstance (Module.Finite.finiteType B)
  have : FaithfulSMul A (FractionRing B) :=
    FaithfulSMul.trans A B (FractionRing B)
  let := FractionRing.liftAlgebra A (FractionRing B)
  let e : (FractionRing A ⊗[A] B) ≃ₐ[FractionRing A] FractionRing B :=
    finiteGenericFiberAlgEquiv
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.base_change A (FractionRing A) B
  have : FiniteDimensional (FractionRing A) (FractionRing B) :=
    Module.Finite.equiv e.toLinearEquiv
  exact HilbertianFields.exists_equivariant_algebraic_point HilbertianFields.isHilbertian_rat
    (FractionRing A) (FractionRing B) Ω (fun σ ↦ (g σ).toRingEquiv.toRingHom)
    (algebraMap B (FractionRing B)) (fun σ ↦ exists_fraction_lift (g σ))

end EtaleFundamentalGroups
