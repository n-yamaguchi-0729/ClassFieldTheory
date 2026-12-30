/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic

/-! # Detecting nonproperness by a closed point at infinity -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Compactification with dense image. The boundary contains a closed
point, without a normality or quasi-projectivity assumption. -/
theorem Scheme.Hom.exists_dense_boundary (h : ¬ IsProper p) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) (j : X ⟶ Y),
      IsDominant j ∧ IsProper q ∧ IsOpenImmersion j ∧ j ≫ q = p ∧
        ∃ y : closedPoints Y, y.val ∉ Set.range j := by
  obtain ⟨c, hc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace p
  let j := c.immersion.toImage
  let q := c.immersion.imageι ≫ c.toBase
  have hq : j ≫ q = p := by
    dsimp only [j, q]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, c.immersion_toBase]
  have hproper : IsProper q := by unfold q; infer_instance
  have := q.arithmetic_jacobson
  have hn : (Set.range j)ᶜ.Nonempty := by
    apply Set.nonempty_compl.mpr
    intro he
    have : IsIso j :=
      (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance, ⟨Set.range_eq_univ.mp he⟩⟩
    exact h (hq ▸ (inferInstance : IsProper (j ≫ q)))
  obtain ⟨y, hy, hcl⟩ := nonempty_inter_closedPoints hn
    j.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
  exact ⟨_, q, j, inferInstance, hproper, inferInstance, hq, ⟨y, hcl⟩, hy⟩

end AlgebraicGeometry
