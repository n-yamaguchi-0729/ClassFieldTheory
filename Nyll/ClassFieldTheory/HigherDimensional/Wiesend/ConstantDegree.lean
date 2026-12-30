/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FieldInterpolation
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension

/-! # Degrees and specialization over a larger constant field -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E F : Type u} [Field k] [Finite k] [Field E] [Finite E] [Field F] [Finite F]
    {X Y : Scheme.{u}}

theorem degree_fieldPoint (q : Y ⟶ Spec (.of E)) [LocallyOfFiniteType q] [IsSeparated q]
    [Algebra E F] (a : Spec (.of F) ⟶ Y) (ha : a ≫ q = Spec.algebraMap E F) :
    let := LocallyOfFiniteType.jacobsonSpace q
    let := ZeroCycle.isFinite_fieldPoint q a
    ZeroCycle.degree q (ZeroCycle.fieldPoint a) = (Module.finrank E F : ℤ) := by
  intro jac fin
  rw [ZeroCycle.fieldPoint, ← AddMonoidHom.comp_apply, ZeroCycle.degree_push, ha,
    ZeroCycle.spectrumPoint, ZeroCycle.degree_point, ZeroCycle.residueDegree_specMap]

/-- The degree of classes with respect to an extension of the base field
is an integer even when the original degree is not surjective. -/
theorem exists_constant_degree [Algebra k E] (r : Y ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    (q : Y ⟶ Spec (.of E)) (hr : q ≫ Spec.algebraMap k E = r) :
    ∃ d : Classes r →+ ℤ, Continuous d ∧
      ∀ a, d (cycles r a) = ZeroCycle.degree q a := by
  let n : ℤ := Module.finrank k E
  have hn : n ≠ 0 := Int.natCast_ne_zero.mpr Module.finrank_pos.ne'
  let f (a : Classes r) := degree r a / n
  have hc : Continuous f := (continuous_of_discreteTopology (f := fun z : ℤ ↦ z / n)).comp
    (continuous_degree r)
  have hs (a : ZeroCycle Y) : degree r (cycles r a) = n * ZeroCycle.degree q a := by
    rw [degree_cycles, ← hr, ZeroCycle.degree_comp_specMap E q, AddMonoidHom.smul_apply,
      nsmul_eq_mul]
  have he (a : ZeroCycle Y) : f (cycles r a) = ZeroCycle.degree q a := by
    unfold f
    rw [hs, Int.mul_ediv_cancel_left _ hn]
  have h : (fun a ↦ n * f a) = degree r := by
    refine (cycles_dense r).equalizer (continuous_const.mul hc) (continuous_degree r) ?_
    funext a
    exact (congrArg (n * ·) (he a)).trans (hs a).symm
  have hv (a : Classes r) : n * f a = degree r a := congr_fun h a
  refine ⟨AddMonoidHom.mk' f ?_, hc, he⟩
  intro a b
  apply mul_left_cancel₀ hn
  rw [mul_add, hv, hv, hv, map_add]

end HigherDimensionalClassFieldTheory.Wiesend
