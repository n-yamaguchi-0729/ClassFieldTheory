/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue

/-! # The degree of a zero-cycle and its behavior under pushforward -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ZeroCycle

variable {X Y S : Scheme.{u}}

/-- The degree over a base is computed before quotienting by rational equivalence.
For a scheme over a field the multiplicity is the absolute residue degree over that field. -/
def degree (c : X ⟶ S) : ZeroCycle X →+ ℤ :=
  lift fun x ↦ (c.residueDegree x.val : ℤ)

@[simp]
theorem degree_point (c : X ⟶ S) (x : closedPoints X) :
    degree c (point x) = c.residueDegree x.val :=
  lift_point _ x

/-- Pushing forward preserves degrees over the base. -/
theorem degree_push (f : X ⟶ Y) [JacobsonSpace Y] [LocallyOfFiniteType f]
    (c : Y ⟶ S) : (degree c).comp (push f) = degree (f ≫ c) := by
  apply hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, push_point, map_nsmul, degree_point, degree_point,
    residueDegree_comp, Int.natCast_mul, nsmul_eq_mul, mul_comm]
  rfl

/-- A closed point has degree one if the residual extension is trivial.
This criterion uses only the sizes of the fields. -/
theorem degree_one_iff_card {k : Type u} [Field k] [Finite k]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] (x : closedPoints X) :
    degree c (point x) = 1 ↔ Nat.card (X.residueField x.val) = Nat.card k := by
  have := c.finite_residueField_of_closed x
  let := Fintype.ofFinite k
  have hk : 1 < Nat.card k := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have he := Nat.card_congr
    (Scheme.Spec.residueFieldIsoOfField (c x.val)).commRingCatIsoToRingEquiv.toEquiv
  rw [degree_point, c.card_residueField_pow x.val, he, ← Nat.cast_one (R := ℤ),
    Nat.cast_inj, ← Nat.pow_right_inj hk, pow_one]

end AlgebraicGeometry.ZeroCycle
