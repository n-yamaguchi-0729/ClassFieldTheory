/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferReciprocity
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferStep
public import Nyll.SchemeTheory.Nisnevich.MilnorFiniteField

/-!
# The polynomial transfer as a power-basis transfer

The class of `X` in a monic irreducible quotient gives a distinguished
power basis. The corresponding transfer is the one used in reciprocity
on the projective line.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field quotient_finite

variable {F : Type u} [Field F] {n : ℕ}

variable {d : ℕ} (p : MonicIrreducibleOfDegree F d)

local notation "Q" => (Polynomial F ⧸ Ideal.span {poly p})

/-- The power basis of the polynomial field quotient. -/
def quotientBasis : PowerBasis F Q := AdjoinRoot.powerBasis (ne_zero p)

theorem quotientBasis_aeval (f : Polynomial F) :
    Polynomial.aeval (quotientBasis p).gen f = Ideal.Quotient.mk _ f := by
  change Polynomial.aeval (AdjoinRoot.powerBasis (ne_zero p)).gen f = AdjoinRoot.mk _ f
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq]

local notation "q" => minpolyOfDegree F (PowerBasis.isIntegral_gen (quotientBasis p))

theorem quotientBasis_minpoly : poly (q) = poly p :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic p) (ne_zero p)

theorem factorMap_quotientBasis (h : poly (q) ∣ (poly p).map (RingHom.id F)) :
    factorMap (RingHom.id F) h = (quotEquiv (quotientBasis p)).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [factorMap_poly, Polynomial.map_id]
  change _ = quotEquiv (quotientBasis p) (Ideal.Quotient.mk _ f)
  rw [← quotientBasis_aeval p, quotEquiv_aeval]

theorem transfer_quotientBasis : transfer (quotientBasis p) = simpleMilnorNorm p := by
  have h : poly (q) = (poly p).map (RingHom.id F) := by
    rw [Polynomial.map_id, quotientBasis_minpoly]
  apply AddMonoidHom.ext
  intro x
  rw [← milnorKRingMap_id_apply (simpleMilnorNorm p x),
    simpleTransfer_baseChange_single (RingHom.id F) p (q) h, factorMap_quotientBasis,
    transfer_apply]

theorem usesSimpleTransfer_of_powerBasis
    (h : ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      (b : PowerBasis F E), milnorKNormRing F E = transfer b) :
    UsesSimpleTransfer F n := by
  intro m r x
  rw [toMilnorRing_fieldNorm, h _ (quotientBasis r), transfer_quotientBasis]

theorem usesSimpleTransfer_finite (F : Type u) [Field F] [Finite F] (n : ℕ) :
    UsesSimpleTransfer F n := by
  match n with
  | 0 => exact fun {_} p => usesSimpleTransfer_zero F p
  | 1 => exact fun {_} p => usesSimpleTransfer_one F p
  | n + 2 =>
    intro m r x
    have he := simpleMilnorNorm_mem_milnorKGrading r (toMilnorRing_mem x)
    rw [← range_toMilnorRing] at he
    obtain ⟨y, hy⟩ := he
    rw [← hy, eq_zero_of_finite y, eq_zero_of_finite (fieldNorm _ _ _ _)]

end AlgebraicGeometry.RingMilnor.BassTate
