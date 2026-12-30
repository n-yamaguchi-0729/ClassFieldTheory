/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.DegreeSplitting
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The quotient by a degree-one cycle class -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p]
    {b : ChowZero p} (hb : degree p b = 1)

include hb in
/-- Among classes of a prescribed signed degree, the multiples of the splitting
class pick out precisely one representative. -/
theorem mem_zmultiples_iff_degree (a : ChowZero p) :
    a ∈ AddSubgroup.zmultiples b ↔ a = degree p a • b := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, rfl⟩
    rw [map_zsmul, hb, zsmul_one, Int.cast_id]
  · exact fun h ↦ ⟨_, h.symm⟩

/-- Quotienting by a degree-one class removes the full degree summand. -/
def degreeQuotientEquiv : (ChowZero p ⧸ AddSubgroup.zmultiples b) ≃+ (degree p).ker := by
  let f := (AddMonoidHom.fst (degree p).ker ℤ).comp (degreeSplitting hb).toAddMonoidHom
  have hk : AddSubgroup.zmultiples b = f.ker := by
    apply AddSubgroup.ext
    intro a
    rw [mem_zmultiples_iff_degree hb, AddMonoidHom.mem_ker, Subtype.ext_iff]
    exact sub_eq_zero.symm
  have hf : Function.Surjective f := fun a ↦
    ⟨(degreeSplitting hb).symm (a, 0), congrArg Prod.fst
      ((degreeSplitting hb).apply_symm_apply (a, 0))⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

/-- Normalization of a class is computed by subtracting its degree times
the splitting class. -/
theorem degreeQuotientEquiv_mk (a : ChowZero p) :
    (degreeQuotientEquiv hb (QuotientAddGroup.mk a)).val = a - degree p a • b := rfl

include hb in
/-- Equality in the quotient detects rational equivalence at fixed degree. -/
theorem sub_mem_zmultiples_iff {a c : ChowZero p} (h : degree p a = degree p c) :
    a - c ∈ AddSubgroup.zmultiples b ↔ a = c := by
  rw [mem_zmultiples_iff_degree hb, map_sub, h, sub_self, zero_zsmul, sub_eq_zero]

end AlgebraicGeometry.ChowZero
