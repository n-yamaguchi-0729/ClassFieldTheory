/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! # Orders at places represented by scheme stalks -/

public section

universe u

open AlgebraicGeometry

namespace AlgebraicCurve.Place

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [Algebra k X.functionField]

/-- The length-theoretic order at a codimension-one point agrees with the
normalized order of a place whose valuation ring is the given stalk. -/
theorem ord_eq_scheme_ord (v : Place k X.functionField) {x : X} (hx : Order.coheight x = 1)
    (e : X.presheaf.stalk x ≃+* v.toValuationSubring)
    (he : ∀ a, (e a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a)
    {f : X.functionField} (hf : f ≠ 0) : v.ord f = X.ord f x := by
  let R := X.presheaf.stalk x
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have he' (a : v.toValuationSubring) :
      (a : X.functionField) = algebraMap R X.functionField (e.symm a) := by
    rw [← he, e.apply_symm_apply]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hirr : Irreducible (e.symm π) := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hπ
  have hπ0 : (π : X.functionField) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
  have hπ1 : X.ord (π : X.functionField) x = 1 := by
    rw [Scheme.ord_eq_iff hx hπ0, he' π, Scheme.ordHom, Ring.ordFrac_eq_ord]
    exact Ring.ordMonoidWithZeroHom_eq_coe R (n := 1)
      (mem_nonZeroDivisors_of_ne_zero hirr.ne_zero)
      (Ring.ord_of_irreducible hirr)
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  have hu0 : (u.val : X.functionField) ≠ 0 := Subtype.coe_ne_coe.mpr u.ne_zero
  have hu1 : X.ord (u.val : X.functionField) x = 0 := by
    rw [he']
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (u.isUnit.map e.symm)
  conv_rhs => rw [hu, Scheme.ord_mul hu0 (zpow_ne_zero _ hπ0), hu1, Scheme.ord_zpow,
    hπ1, mul_one, zero_add]

end AlgebraicCurve.Place
