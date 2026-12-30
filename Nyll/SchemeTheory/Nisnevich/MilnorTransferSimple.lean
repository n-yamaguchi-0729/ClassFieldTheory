/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferBaseChange
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferProjection

/-!
# Bass–Tate transfer for a specified primitive element

A power basis identifies its field with the quotient by the minimal
polynomial of the given generator. We use this presentation to carry
the transfer and its degree and projection formulas to the field.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (b : PowerBasis F E)

local notation "p" => minpolyOfDegree F b.isIntegral_gen

/-- The polynomial quotient presentation attached to a power basis. -/
def quotEquiv : E ≃ₐ[F] (Polynomial F ⧸ Ideal.span {poly (p)}) :=
  (AdjoinRoot.equiv' (minpoly F b.gen) b
    ((AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self) (minpoly.aeval _ _)).symm

theorem quotEquiv_aeval (f : Polynomial F) :
    quotEquiv b (Polynomial.aeval b.gen f) = Ideal.Quotient.mk _ f := by
  change (AdjoinRoot.equiv' (minpoly F b.gen) b _ _).symm _ = _
  rw [AdjoinRoot.equiv'_symm_apply, PowerBasis.lift_aeval, AdjoinRoot.aeval_eq]
  rfl

theorem quotEquiv_comp :
    (quotEquiv b).toRingEquiv.toRingHom.comp (algebraMap F E) =
      algebraMap F (Polynomial F ⧸ Ideal.span {poly (p)}) :=
  RingHom.ext (quotEquiv b).commutes

/-- The simple transfer with a prescribed power basis. -/
def transfer : MilnorKRing E →+ MilnorKRing F :=
  (simpleMilnorNorm (p)).comp
    (milnorKRingMap (quotEquiv b).toRingEquiv.toRingHom).toAddMonoidHom

theorem transfer_apply (x : MilnorKRing E) :
    transfer b x = simpleMilnorNorm (p)
      (milnorKRingMap (quotEquiv b).toRingEquiv.toRingHom x) :=
  rfl

theorem isMilnorNorm_transfer : IsMilnorNorm F E (transfer b) := by
  refine ⟨fun hx => ?_, ?_, fun u => ?_, fun y x => ?_, fun x y => ?_⟩
  · rw [transfer_apply]
    exact simpleMilnorNorm_mem_milnorKGrading _ (milnorKRingMap_mem_milnorKGrading _ hx)
  · rw [transfer_apply, map_one, simpleMilnorNorm_one, b.finrank, b.natDegree_minpoly]
  · rw [transfer_apply, milnorKRingMap_milnorKSymbol, simpleMilnorNorm_milnorKSymbol]
    congr 1
    exact Units.ext (Algebra.norm_eq_of_algEquiv (quotEquiv b) (u : E))
  · rw [transfer_apply, map_mul, milnorKRingMap_comp_apply, quotEquiv_comp,
      simpleMilnorNorm_map_mul, transfer_apply]
  · rw [transfer_apply, map_mul, milnorKRingMap_comp_apply, quotEquiv_comp,
      simpleMilnorNorm_mul_map, transfer_apply]

theorem transfer_map (x : MilnorKRing F) :
    transfer b (milnorKRingMap (algebraMap F E) x) = Module.finrank F E • x := by
  have h := (isMilnorNorm_transfer b).map_mul_left x 1
  rw [mul_one, (isMilnorNorm_transfer b).map_one, mul_smul_comm, mul_one,
    natCast_zsmul] at h
  exact h

end AlgebraicGeometry.RingMilnor.BassTate
