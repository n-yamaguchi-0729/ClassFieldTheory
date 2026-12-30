/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenIntersectionSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormZero
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFieldPair

/-! # The determinant representing a twice iterated residue on a prime divisor -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 2) (p : HeightOnePrime R)

section

variable [IsLocalRing (R ⧸ p.val.asIdeal)]

local notation "A" => R ⧸ p.val.asIdeal

omit [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing (R ⧸ p.val.asIdeal)] in
private theorem regular_mod {a : R} (h : a ∉ p.val.asIdeal) :
    _root_.IsRegular (algebraMap R (A) a) :=
  isRegular_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr h)

include hdim in
theorem exists_slice_of_divisor {x y : R} (hp : p.val.asIdeal = Ideal.span {x})
    (hy : y ∉ p.val.asIdeal) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Nonempty (Det.Slice x y M) := by
  let : IsLocalHom (algebraMap R (A)) := IsLocalHom.of_surjective _
    (Ideal.Quotient.mk_surjective (I := p.val.asIdeal))
  refine Det.exists_slice (S := A) (branchResidueEquiv p).bijective Ideal.Quotient.mk_surjective
    ?_ (curveDimension hdim p) (regular_mod p hy).isSMulRegular
  intro a
  exact Ideal.Quotient.eq_zero_iff_mem.trans (by rw [hp, Ideal.mem_span_singleton])

omit [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing (R ⧸ p.val.asIdeal)] in
private theorem germ_map_units {a : R} (h : a ∉ p.val.asIdeal) :
    (germ p a h).toMul = (IsLocalization.map_units (Kappa p)
      (⟨algebraMap R (A) a, isRegular_iff_mem_nonZeroDivisors.mp
        (regular_mod p h)⟩ : nonZeroDivisors (A))).unit := by
  apply Units.ext
  rfl

theorem boundaryAt_symbol [IsNagataRing R] (a : Fin 2 → (Kappa p)ˣ) :
    (toUnits (boundaryAt hdim p 1 (symbol a))).toMul =
      Units.map (branchResidueEquiv p).symm.toMonoidHom
        (tameSymbol (K := Kappa p) (curveDimension hdim p) (a 1) (a 0)) := by
  let : Module.Finite (A) (Normalization p) := normalization_finite p
  rw [boundaryAt_apply, ← AddMonoidHom.comp_apply, map_toUnits,
    AddMonoidHom.comp_apply, ← toUnits_oneDimResidue_symbol]
  rfl

theorem intersectionSymbol_boundaryAt [IsNagataRing R] {x y z : R}
    (hp : p.val.asIdeal = Ideal.span {x}) (hy : y ∉ p.val.asIdeal) (hz : z ∉ p.val.asIdeal) :
    Det.IsIntersectionSymbol x y z (toUnits (boundaryAt hdim p 1
      (fieldPair (germ p z hz).toMul (germ p y hy).toMul))).toMul := by
  let : IsLocalHom (algebraMap R (A)) := IsLocalHom.of_surjective _
    (Ideal.Quotient.mk_surjective (I := p.val.asIdeal))
  rw [fieldPair_eq, boundaryAt_symbol]
  change Det.IsIntersectionSymbol x y z
    (Units.map (branchResidueEquiv p).symm.toMonoidHom
      (tameSymbol (K := Kappa p) (curveDimension hdim p)
        (germ p y hy).toMul (germ p z hz).toMul))
  rw [germ_map_units p hy, germ_map_units p hz,
    TameSymbol.eq_moduleSymbol _ _ _ (regular_mod p hy) (regular_mod p hz)]
  refine Det.moduleSymbol_intersection (S := A) (branchResidueEquiv p).bijective
    Ideal.Quotient.mk_surjective ?_ (curveDimension hdim p)
      (regular_mod p hy).isSMulRegular (regular_mod p hz).isSMulRegular
  intro a
  exact Ideal.Quotient.eq_zero_iff_mem.trans (by rw [hp, Ideal.mem_span_singleton])

end

end AlgebraicGeometry.RingMilnor.Surface.Gersten
