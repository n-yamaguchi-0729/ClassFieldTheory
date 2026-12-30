/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCycle

/-! # Orders of the restrictions of rational functions to a prime divisor

Representatives from the local ring suffice to generate each summand.
Their orders are lengths of the corresponding intersection rings.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (p : HeightOnePrime R)

/-- Restrict an element of the local ring to the generic point of a prime divisor. -/
def germ (x : R) (hx : x ∉ p.val.asIdeal) : Additive (Kappa p)ˣ :=
  Additive.ofMul (Units.mk0 (algebraMap R (Kappa p) x)
    (Ideal.algebraMap_residueField_eq_zero.not.mpr hx))

@[simp]
theorem germ_val (x : R) (hx : x ∉ p.val.asIdeal) :
    ((germ p x hx).toMul : Kappa p) = algebraMap R (Kappa p) x := rfl

theorem germ_congr {x y : R} (hx : x ∉ p.val.asIdeal) (hy : y ∉ p.val.asIdeal)
    (h : x - y ∈ p.val.asIdeal) : germ p x hx = germ p y hy := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [germ_val, germ_val, ← sub_eq_zero, ← map_sub]
  exact Ideal.algebraMap_residueField_eq_zero.mpr h

theorem germ_mul {x y : R} (hx : x ∉ p.val.asIdeal) (hy : y ∉ p.val.asIdeal)
    (h : x * y ∉ p.val.asIdeal) :
    germ p (x * y) h = germ p x hx + germ p y hy := by
  apply Additive.toMul.injective
  apply Units.ext
  exact map_mul (algebraMap R (Kappa p)) x y

theorem exists_germ (a : nonZeroDivisors (R ⧸ p.val.asIdeal)) :
    ∃ (x : R) (hx : x ∉ p.val.asIdeal),
      Additive.ofMul (regularFractionUnit (Q := Kappa p) a) = germ p x hx := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a : R ⧸ p.val.asIdeal)
  have hx' : x ∉ p.val.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hx]
    exact mem_nonZeroDivisors_iff_ne_zero.mp a.property
  refine ⟨x, hx', ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change (regularFractionUnit (Q := Kappa p) a : Kappa p) = _
  rw [regularFractionUnit_val, ← hx]
  rfl

/-- Every rational function on the divisor is a quotient of two restrictions. -/
theorem exists_germ_sub (z : Additive (Kappa p)ˣ) :
    ∃ (x y : R) (hx : x ∉ p.val.asIdeal) (hy : y ∉ p.val.asIdeal),
      z = germ p x hx - germ p y hy := by
  obtain ⟨a, b, hab⟩ := exists_regularFractionUnit_div (A := R ⧸ p.val.asIdeal) z.toMul
  obtain ⟨x, hx, ha⟩ := exists_germ p a
  obtain ⟨y, hy, hb⟩ := exists_germ p b
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← ha, ← hb, sub_eq_add_neg]
  exact congrArg Additive.ofMul hab

variable [IsNoetherianRing R] (hdim : ringKrullDim R = 2)

include hdim

theorem branchOrder_germ (x : R) (hx : x ∉ p.val.asIdeal) :
    branchOrder hdim p (germ p x hx) =
      ((Ring.ord (R ⧸ p.val.asIdeal) (Ideal.Quotient.mk p.val.asIdeal x)).toNat : ℤ) := by
  let : Ring.KrullDimLE 1 (R ⧸ p.val.asIdeal) :=
    krullDimLE_quotient_of_height_eq_one hdim p.val.asIdeal p.property
  exact ordInt_algebraMap (R ⧸ p.val.asIdeal) (K := Kappa p)
    (Ideal.Quotient.mk p.val.asIdeal x) (Ideal.Quotient.eq_zero_iff_mem.not.mpr hx)
    (Ideal.algebraMap_residueField_eq_zero.not.mpr hx)

/-- The order of a fraction is the difference of two lengths. -/
theorem branchOrder_germ_sub (x y : R) (hx : x ∉ p.val.asIdeal) (hy : y ∉ p.val.asIdeal) :
    branchOrder hdim p (germ p x hx - germ p y hy) =
      ((Module.length (R ⧸ p.val.asIdeal)
        ((R ⧸ p.val.asIdeal) ⧸ Ideal.span {Ideal.Quotient.mk p.val.asIdeal x})).toNat : ℤ) -
      ((Module.length (R ⧸ p.val.asIdeal)
        ((R ⧸ p.val.asIdeal) ⧸ Ideal.span {Ideal.Quotient.mk p.val.asIdeal y})).toNat : ℤ) := by
  rw [map_sub, branchOrder_germ, branchOrder_germ]
  rfl

theorem branchOrder_germ_nonneg (x : R) (hx : x ∉ p.val.asIdeal) :
    0 ≤ branchOrder hdim p (germ p x hx) := by
  rw [branchOrder_germ]
  exact Int.natCast_nonneg _

theorem branchOrder_germ_unit (x : R) (hx : x ∉ p.val.asIdeal) (hu : IsUnit x) :
    branchOrder hdim p (germ p x hx) = 0 := by
  rw [branchOrder_germ, Ring.ord_of_isUnit (hu.map _)]
  rfl

theorem branchOrder_germ_pos [IsLocalRing R] (x : R) (hx : x ∉ p.val.asIdeal)
    (hn : ¬ IsUnit x) : 0 < branchOrder hdim p (germ p x hx) := by
  let : Ring.KrullDimLE 1 (R ⧸ p.val.asIdeal) :=
    krullDimLE_quotient_of_height_eq_one hdim p.val.asIdeal p.property
  let : IsLocalHom (Ideal.Quotient.mk p.val.asIdeal) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [branchOrder_germ]
  apply Nat.cast_pos.mpr
  refine ENat.toNat_pos ?_ (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr
    (Ideal.Quotient.eq_zero_iff_mem.not.mpr hx)))
  apply ne_of_gt
  refine Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr ?_)
  exact Ideal.span_singleton_eq_top.not.mpr
    (fun h => hn (isUnit_of_map_unit (Ideal.Quotient.mk p.val.asIdeal) x h))

end AlgebraicGeometry.RingMilnor.Surface
