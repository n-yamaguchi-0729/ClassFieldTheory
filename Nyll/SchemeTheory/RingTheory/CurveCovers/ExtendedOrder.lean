/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.LineOrder
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.LinearAlgebra.Dimension.Domain

/-! # Étale extensions of normal polynomial charts -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial
open scoped IntermediateField

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable (O : LineOrder k K) (L : Type u) [Field L] [Algebra k L] [Algebra K L]

/-- A normal order in an extension of function fields, with its finite
étale structure over the original chart. -/
structure ExtendedOrder where
  /-- Order in the larger field. -/
  C : LineOrder k L
  /-- Base homomorphism. -/
  [act : Algebra O.A C.A]
  /-- Compatibility with constants. -/
  [const : IsScalarTower k O.A C.A]
  /-- Compatibility with the polynomial parameter. -/
  [tower : IsScalarTower k[X] O.A C.A]
  /-- Finiteness over the original chart. -/
  [finite : Module.Finite O.A C.A]
  /-- The extension is étale. -/
  [etale : Etale O.A C.A]
  /-- The extension is injective. -/
  [faithful : FaithfulSMul O.A C.A]
  /-- The maps agree at the generic point. -/
  commutes (a : O.A) : algebraMap C.A L (algebraMap O.A C.A a) =
    algebraMap K L (algebraMap O.A K a)

attribute [instance] ExtendedOrder.act ExtendedOrder.const ExtendedOrder.tower
  ExtendedOrder.finite ExtendedOrder.etale ExtendedOrder.faithful

/-- Construct the extended order from an étale normalization. -/
theorem extended_order_of_etale [IsScalarTower k K L] [Algebra O.A L]
    [IsScalarTower O.A K L] [FiniteDimensional K L] [Etale O.A (integralClosure O.A L)] :
    Nonempty (ExtendedOrder O L) := by
  let S := integralClosure O.A L
  have : IsScalarTower k O.A L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k O.A K,
      ← IsScalarTower.algebraMap_apply]
  have : Module.Finite O.A S := Algebra.IsIntegral.finite
  have : IsFractionRing S L :=
    IsIntegralClosure.isFractionRing_of_finite_extension O.A K L S
  have : IsIntegrallyClosed S := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : FaithfulSMul O.A S := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y he ↦ by
    apply IsFractionRing.injective O.A K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply O.A S L, IsScalarTower.algebraMap_apply O.A S L, he]
  let : Algebra k[X] S := ((algebraMap O.A S).comp (algebraMap k[X] O.A)).toAlgebra
  have : IsScalarTower k[X] O.A S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k[X] S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k O.A S, IsScalarTower.algebraMap_apply k k[X] O.A,
      ← IsScalarTower.algebraMap_apply]
  have : Module.Finite k[X] S := Module.Finite.trans O.A _
  have : FaithfulSMul k[X] S := FaithfulSMul.trans k[X] O.A S
  obtain ⟨d, hd, h⟩ := O.denominator
  let C : LineOrder k L := ⟨S, d, hd, h.trans S⟩
  refine ⟨C, fun a ↦ ?_⟩
  change algebraMap S L (algebraMap O.A S a) = _
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {O L}

/-- The rational parameter pulls back along an extension. -/
lemma ExtendedOrder.parameter_eq (D : ExtendedOrder O L) :
    parameter k D.C.A L = algebraMap K L (parameter k O.A K) := by
  unfold parameter
  rw [IsScalarTower.algebraMap_apply k[X] O.A D.C.A, D.commutes]

/-- The polynomial rank multiplies by the degree of the extension. -/
lemma ExtendedOrder.rank_eq (D : ExtendedOrder O L) :
    Module.finrank k[X] D.C.A = Module.finrank k[X] O.A * Module.finrank K L := by
  let : Algebra O.A L := ((algebraMap K L).comp (algebraMap O.A K)).toAlgebra
  have : IsScalarTower O.A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O.A D.C.A L := IsScalarTower.of_algebraMap_eq fun a ↦ (D.commutes a).symm
  rw [IsFractionRing.finrank_eq O.A K D.C.A L,
    Algebra.IsAlgebraic.finrank_mul_finrank]

end Algebra.CurveCovers
