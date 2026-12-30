/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.SchemeTheory.Divisors.Basic
public import Mathlib.AlgebraicGeometry.Properties

/-! # Cartier complements in affine opens -/

public section

universe u

namespace AlgebraicGeometry.Scheme

open IdealSheafData

/-- On an integral affine scheme every open neighborhood contains a
neighborhood of the same point cut out by one effective Cartier divisor. -/
theorem exists_cartier_complement_le {X : Scheme.{u}} [IsIntegral X] [IsAffine X]
    (U : X.Opens) (x : U) :
    ∃ D : X.EffectiveCartierDivisor, x.val ∈ D.val.supportComplement ∧
      D.val.supportComplement ≤ U := by
  obtain ⟨f, hf, hx⟩ := (isAffineOpen_top X).exists_basicOpen_le x (by trivial)
  have hn : f ≠ 0 := by
    intro he
    rw [he, basicOpen_zero] at hx
    exact hx
  let I := ofIdealTop (X := X) (Ideal.span {f})
  have hI : I.IsEffectiveCartier := fun _ =>
    ⟨⟨⊤, isAffineOpen_top X⟩, trivial, f, IsRegular.of_ne_zero hn,
      equivOfIsAffine.apply_symm_apply _⟩
  have h : I.supportComplement = X.basicOpen f := by
    ext y
    change y ∉ (I.support : Set X) ↔ _
    simp only [I, coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton,
      Set.mem_compl_iff, not_not]
  exact ⟨⟨I, hI⟩, h.symm ▸ hx, h.le.trans hf⟩

end AlgebraicGeometry.Scheme
