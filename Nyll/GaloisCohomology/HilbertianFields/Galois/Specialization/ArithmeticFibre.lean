/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.NormalEnvelope
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.FiniteAlgebra
public import Nyll.GaloisCohomology.HilbertianFields.RationalNumbers.Hilbertian
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Filter
public import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # Inert algebraic points on arithmetic schemes -/

public section

open Filter

namespace HilbertianFields

open IntermediateField

universe u

variable {k : Type u} [Field k] [CharZero k] (hk : IsHilbertian k)
    (K L Ω : Type*) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Field Ω] [Algebra k Ω] [IsGalois k Ω] [IsAlgClosed Ω]

include hk

/-- Embed an extension of a finitely generated field of characteristic
zero into a field of germs, lifting every automorphism over the base. -/
theorem exists_arithmetic_germ :
    ∃ (I : Type u) (D : Ultrafilter I) (b : L →+* Germ D.toFilter Ω),
      ∀ σ : Gal(L/K), ∃ τ : I → Gal(Ω/k), ∀ t, germAction D τ (b t) = b (σ t) := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k K
  let e := (Fintype.equivFin s).symm
  let x := (Subtype.val : s → K) ∘ e
  have hx : IsTranscendenceBasis k x := hs.comp_equiv e
  let F := adjoin k (Set.range x)
  have : Algebra.IsAlgebraic F K := hx.isAlgebraic_field
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : FiniteDimensional F L := Module.Finite.trans K L
  obtain ⟨D, hd⟩ := hk.exists_hilbertPoint (Fin (Fintype.card s))
  let E := hx.1.aevalEquivField.symm.trans hd.independent.aevalEquivField
  obtain ⟨b, hb⟩ := hd.exists_equivariant_embedding (Ω := Ω) E.toRingEquiv L
  exact ⟨_, D, b, fun σ ↦ hb (σ.restrictScalars F)⟩

/-- A finite type integral model of a field extension has an algebraic
point where every prescribed deck transformation is induced by an
automorphism of the algebraic closure of the rationals. -/
theorem exists_equivariant_algebraic_point {B G : Type*} [CommRing B] [Algebra.FiniteType ℤ B]
    [Finite G] (a : G → (B →+* B)) (i : B →+* L)
    (h : ∀ g, ∃ σ : Gal(L/K), ∀ t, σ (i t) = i (a g t)) :
    ∃ f : B →+* Ω, ∀ g, ∃ τ : Gal(Ω/k), ∀ t, τ (f t) = f (a g t) := by
  obtain ⟨I, D, b, hb⟩ := exists_arithmetic_germ hk K L Ω
  apply exists_equivariant_hom D a (b.comp i)
  intro g
  obtain ⟨σ, hσ⟩ := h g
  obtain ⟨τ, hτ⟩ := hb σ
  refine ⟨τ, fun t ↦ ?_⟩
  rw [RingHom.comp_apply, hτ, hσ, RingHom.comp_apply]

end HilbertianFields
