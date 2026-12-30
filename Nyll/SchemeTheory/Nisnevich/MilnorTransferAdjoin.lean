/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferSimpleChange

/-!
# The adjoin-simple and trivial steps of a Milnor norm tower

These comparisons let us work with generators throughout while retaining
the norm maps already defined on the intermediate fields of a tower.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (b : PowerBasis F E)

open IntermediateField

section Adjoin

variable {a : E} (ha : _root_.IsIntegral F a)

local notation "p" => minpolyOfDegree F (PowerBasis.isIntegral_gen (adjoin.powerBasis ha))
local notation "q" => minpolyOfDegree F ha

theorem adjoinSimpleEquivQuot_aeval (f : Polynomial F) :
    adjoinSimpleEquivQuot F ha (Polynomial.aeval (adjoin.powerBasis ha).gen f) =
      Ideal.Quotient.mk _ f := by
  change (adjoinRootEquivAdjoin F ha).symm (Polynomial.aeval (AdjoinSimple.gen F a) f) =
    AdjoinRoot.mk _ f
  rw [← Polynomial.aeval_algHom_apply, adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.aeval_eq]

theorem factorMap_adjoin (h : poly (q) ∣ (poly (p)).map (RingHom.id F)) :
    (factorMap (RingHom.id F) h).comp (quotEquiv (adjoin.powerBasis ha)).toRingEquiv.toRingHom =
      (adjoinSimpleEquivQuot F ha).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨f, _, rfl⟩ := (adjoin.powerBasis ha).exists_eq_aeval x
  change factorMap (RingHom.id F) h (quotEquiv (adjoin.powerBasis ha) _) =
    adjoinSimpleEquivQuot F ha _
  rw [quotEquiv_aeval, factorMap_poly, Polynomial.map_id, adjoinSimpleEquivQuot_aeval]

theorem transfer_adjoin : transfer (adjoin.powerBasis ha) = milnorKNormAdjoinSimple F ha := by
  have h : poly (q) = (poly (p)).map (RingHom.id F) := by
    change minpoly F a = (minpoly F (adjoin.powerBasis ha).gen).map _
    rw [Polynomial.map_id, adjoin.powerBasis_gen, minpoly_gen]
  apply AddMonoidHom.ext
  intro x
  rw [← milnorKRingMap_id_apply (transfer _ x), transfer_apply,
    simpleTransfer_baseChange_single (RingHom.id F) (p) (q) h,
    milnorKRingMap_comp_apply, factorMap_adjoin]
  rfl

end Adjoin

theorem transfer_self (c : PowerBasis F F) (x : MilnorKRing F) : transfer c x = x := by
  have h := transfer_map c x
  rw [show algebraMap F F = RingHom.id F from rfl, milnorKRingMap_id_apply,
    Module.finrank_self, one_smul] at h
  exact h

theorem transfer_eq_of_bijective [FiniteDimensional F E]
    (h : Function.Bijective (algebraMap F E)) : transfer b = milnorKNormRing F E := by
  have hd : Module.finrank F E = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId F E) h).toLinearEquiv.finrank_eq, Module.finrank_self]
  refine transfer_eq_of_splitUnits (splitUnits_eq_top_of_dim_le_two F b ?_)
    (isMilnorNorm_transfer b) (isMilnorNorm_milnorKNormRing F E)
  rw [← b.finrank, hd]
  decide

end AlgebraicGeometry.RingMilnor.BassTate
