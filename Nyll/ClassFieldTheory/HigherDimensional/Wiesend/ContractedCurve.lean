/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricClassGroup

/-! # Transfer along contracted curves -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : C ⟶ X) [LocallyOfFiniteType f]

/-- The pushforward of divisors along a contracted curve is controlled by
the degree divided by the residue degree of the image point. -/
theorem exists_contracted_transfer (hf : f ≫ p = c) (h : (Set.range f).Subsingleton) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ g : CurveClasses c →+ Classes p, Continuous g ∧ (curveDegree c).ker ≤ g.ker ∧
      ∀ a, g (curveCycles c a) = cycles p (ZeroCycle.push f a) := by
  intro jac
  have := LocallyOfFiniteType.jacobsonSpace c
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C))
    isClosed_univ.isLocallyClosed
  let y := f.onClosedPoints ⟨x, hx⟩
  have hy (z : closedPoints C) : f.onClosedPoints z = y :=
    Subtype.ext (h (Set.mem_range_self _) (Set.mem_range_self _))
  let n : ℤ := p.residueDegree y.val
  have hn : n ≠ 0 := (Int.natCast_pos.mpr (p.residueDegree_pos_of_closed y)).ne'
  let d := ZeroCycle.lift (X := C) fun z => (f.residueDegree z.val : ℤ)
  have hv : ZeroCycle.push f = (zmultiplesHom _ (ZeroCycle.point y)).comp d := by
    apply ZeroCycle.hom_ext
    intro z
    rw [ZeroCycle.push_point, hy, AddMonoidHom.comp_apply]
    unfold d
    rw [ZeroCycle.lift_point]
    exact (natCast_zsmul _ _).symm
  have he (a : ZeroCycle C) : curveDegree c (curveCycles c a) = n * d a := by
    rw [← AddMonoidHom.comp_apply, curveDegree_cycles, ← hf, ← ZeroCycle.degree_push, hv,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change ZeroCycle.degree p (d a • ZeroCycle.point y) = _
    rw [map_zsmul, ZeroCycle.degree_point, zsmul_eq_mul, Int.cast_id, mul_comm]
  let u (a : CurveClasses c) := curveDegree c a / n
  have hu : Continuous u :=
    (continuous_of_discreteTopology (f := fun b : ℤ => b / n)).comp (continuous_curveDegree c)
  have hu' (a : ZeroCycle C) : u (curveCycles c a) = d a := by
    unfold u
    rw [he, Int.mul_ediv_cancel_left _ hn]
  have hh : (fun a => n * u a) = curveDegree c :=
    (curveCycles_dense c).equalizer (continuous_const.mul hu) (continuous_curveDegree c)
      (funext fun a => (congrArg (n * ·) (hu' a)).trans (he a).symm)
  have ha (a : CurveClasses c) : n * u a = curveDegree c a := congr_fun hh a
  let e := AddMonoidHom.mk' u (by
    intro a b
    apply mul_left_cancel₀ hn
    rw [mul_add, ha, ha, ha, map_add])
  let v := (cycles p).comp (zmultiplesHom _ (ZeroCycle.point y))
  refine ⟨v.comp e, (continuous_of_discreteTopology (f := v)).comp hu, ?_, ?_⟩
  · intro a ha
    change v (curveDegree c a / n) = 0
    rw [AddMonoidHom.mem_ker.mp ha, Int.zero_ediv, map_zero]
  intro a
  change v (u (curveCycles c a)) = _
  rw [hu', hv]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
