/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.NormalPair
public import Nyll.SchemeTheory.RingTheory.CurveCovers.GenericDiagonal
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # The normal order associated with a separating coordinate -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial
open scoped IntermediateField

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A normalized polynomial chart inside a function field, including the
generic degree and a denominator for its diagonal. -/
structure LineOrder (k K : Type u) [Field k] [Field K] [Algebra k K] where
  /-- The affine ring. -/
  A : Type u
  /-- Chart ring structure. -/
  [ring : CommRing A]
  /-- The chart is integral. -/
  [domain : IsDomain A]
  /-- The chart is normal. -/
  [normal : IsIntegrallyClosed A]
  /-- Action of the field of constants. -/
  [const : Algebra k A]
  /-- Finite map to the affine line. -/
  [poly : Algebra k[X] A]
  /-- The map to the line is defined over the constant field. -/
  [tower : IsScalarTower k k[X] A]
  /-- Finiteness over the polynomial ring. -/
  [finite : Module.Finite k[X] A]
  /-- Dominance over the line. -/
  [faithful : FaithfulSMul k[X] A]
  /-- Embedding into the specified field. -/
  [emb : Algebra A K]
  /-- The given field is the fraction field. -/
  [frac : IsFractionRing A K]
  /-- The embedding fixes constants. -/
  [scalars : IsScalarTower k A K]
  /-- A nonzero denominator for the diagonal. -/
  denominator : ∃ d : k[X], d ≠ 0 ∧ HasDiagonal k[X] A d

attribute [instance] LineOrder.ring LineOrder.domain LineOrder.normal LineOrder.const
  LineOrder.poly LineOrder.tower LineOrder.finite LineOrder.faithful LineOrder.emb
  LineOrder.frac LineOrder.scalars

private lemma fraction_adjoin {t : K} (ht : Transcendental k t)
    [Algebra k[X] k⟮t⟯] (h : ∀ p : k[X], (algebraMap k[X] k⟮t⟯ p : K) = aeval t p) :
    IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y he ↦
    transcendental_iff_injective.mp ht (by rw [← h, ← h, he])
  apply IsFractionRing.of_field
  rintro ⟨z, hz⟩
  obtain ⟨x, hx, y, hy, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  refine ⟨p, q, Subtype.ext ?_⟩
  change z = (algebraMap k[X] k⟮t⟯ p : K) / (algebraMap k[X] k⟮t⟯ q : K)
  rw [h, h]
  exact he

/-- Construct the normal order by taking the integral closure of the
polynomial ring, using the actual rational subfield of `K`. -/
theorem exists_line_order {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K] :
    ∃ C : LineOrder k K, parameter k C.A K = t ∧
      Module.finrank k[X] C.A = Module.finrank k⟮t⟯ K := by
  let g := aeval (IntermediateField.AdjoinSimple.gen k t) (R := k)
  let : Algebra k[X] k⟮t⟯ := (g : k[X] →+* k⟮t⟯).toAlgebra
  let : Algebra k[X] K := ((aeval t (R := k)) : k[X] →+* K).toAlgebra
  have hg (p : k[X]) : (algebraMap k[X] k⟮t⟯ p : K) = aeval t p :=
    (aeval_algHom_apply k⟮t⟯.val (IntermediateField.AdjoinSimple.gen k t) p).symm
  have : IsFractionRing k[X] k⟮t⟯ := fraction_adjoin ht hg
  have : IsScalarTower k[X] k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun p ↦ (hg p).symm
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c ↦ (aeval_C t c).symm
  let A := integralClosure k[X] K
  have : Module.Finite k[X] A := IsIntegralClosure.finite k[X] k⟮t⟯ K A
  have : IsFractionRing A K := IsIntegralClosure.isFractionRing_of_finite_extension k[X] k⟮t⟯ K A
  have : IsIntegrallyClosed A := integralClosure.isIntegrallyClosedOfFiniteExtension k⟮t⟯
  have : FaithfulSMul k[X] A := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y he ↦
    transcendental_iff_injective.mp ht (congrArg (algebraMap A K) he)
  let C : LineOrder k K := ⟨A, exists_diagonal k[X] A k⟮t⟯ K⟩
  exact ⟨C, aeval_X t, (IsFractionRing.finrank_eq k[X] k⟮t⟯ A K).symm⟩

end Algebra.CurveCovers
