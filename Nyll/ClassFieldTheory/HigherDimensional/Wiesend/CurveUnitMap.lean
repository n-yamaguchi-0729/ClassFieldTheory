/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CompletionKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestComposition
import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion

/-! # Functoriality of ordinary and principal boundary units on curves -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (i : X ⟶ Y) [LocallyOfFiniteType i] (hi : i ≫ d = c)

/-- Extend to completions and compare the kernels. No finiteness
of the original morphism is needed. -/
theorem curveUnits_le_comap_curvePush :
    curveUnits c ≤ (curveUnits d).comap (curvePush c d i hi) := by
  obtain ⟨C, g, a, _, _, _, _, ha, he⟩ := exists_smooth_curve_completion c
  obtain ⟨D, r, b, _, _, _, _, hb, _⟩ := exists_smooth_curve_completion d
  have hib : (i ≫ b) ≫ r = c := by rw [Category.assoc, hb, hi]
  obtain ⟨j, hj, hj'⟩ := he r (i ≫ b) hib
  have : LocallyOfFiniteType (j ≫ r) := by rw [hj]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  have h : (curvePush d r b hb).comp (curvePush c d i hi) =
      (curvePush g r j hj).comp (curvePush c g a ha) := by
    rw [← curvePush_comp c d r i b hi hb hib,
      ← curvePush_comp c g r a j ha hj (hj' ▸ hib)]
    congr 1
    exact hj'.symm
  rw [← curvePush_completion_ker c g a ha, ← curvePush_completion_ker d r b hb]
  intro x hx
  change ((curvePush d r b hb).comp (curvePush c d i hi)) x = 0
  rw [h, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hx, map_zero]

/-- Every map on curves takes principal boundary units to principal
boundary units. The prime-to-characteristic test avoids choices of
uniformizers or of models for a field extension. -/
theorem curveWild_le_comap_curvePush :
    curveWild c ≤ (curveWild d).comap (curvePush c d i hi) := by
  apply (curveWild_le_iff c _ ((isOpen_curveWild d).preimage (continuous_curvePush c d i hi))).mpr
  intro x hx
  obtain ⟨m, hm, h⟩ := (curveWild_le_iff d _ (isOpen_curveWild d)).mp le_rfl
    _ (curveUnits_le_comap_curvePush c d i hi hx)
  refine ⟨m, hm, ?_⟩
  rw [AddSubgroup.mem_comap, map_nsmul]
  exact h

end HigherDimensionalClassFieldTheory.Wiesend
