/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # Splitting the degree by a zero-cycle of degree one -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p]
    {b : ChowZero p} (hb : degree p b = 1)

/-- Splitting off the integer degree requires only a degree-one cycle class.
In particular it does not require a rational point. -/
def degreeSplitting : ChowZero p ≃+ (degree p).ker × ℤ where
  toFun a := (⟨a - degree p a • b, by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hb, zsmul_one, Int.cast_id, sub_self]⟩,
    degree p a)
  invFun a := a.1.val + a.2 • b
  left_inv a := sub_add_cancel _ _
  right_inv := by
    rintro ⟨⟨a, ha⟩, n⟩
    change degree p a = 0 at ha
    have h : degree p (a + n • b) = n := by
      rw [map_add, ha, zero_add, map_zsmul, hb, zsmul_one, Int.cast_id]
    exact Prod.ext (Subtype.ext (by
      change a + n • b - degree p (a + n • b) • b = a
      rw [h, add_sub_cancel_right])) h
  map_add' a c := by
    refine Prod.ext ?_ (map_add (degree p) a c)
    apply Subtype.ext
    change a + c - degree p (a + c) • b = a - degree p a • b + (c - degree p c • b)
    rw [map_add, add_zsmul, sub_add_sub_comm]

/-- The inverse translates each degree-zero class into its prescribed fibre. -/
theorem degreeSplitting_symm_apply (a : (degree p).ker) (n : ℤ) :
    (degreeSplitting hb).symm (a, n) = a.val + n • b := rfl

/-- Every signed degree fibre is a translate of the kernel. -/
def degreeFiberEquiv (n : ℤ) : (degree p).ker ≃ {a : ChowZero p // degree p a = n} where
  toFun a := ⟨a.val + n • b, by
    rw [map_add, show degree p a.val = 0 from a.property, zero_add,
      map_zsmul, hb, zsmul_one, Int.cast_id]⟩
  invFun a := (degreeSplitting hb a.val).1
  left_inv a := congrArg Prod.fst ((degreeSplitting hb).apply_symm_apply (a, n))
  right_inv a := by
    apply Subtype.ext
    change a.val - degree p a.val • b + n • b = a.val
    rw [a.property, sub_add_cancel]

end AlgebraicGeometry.ChowZero
