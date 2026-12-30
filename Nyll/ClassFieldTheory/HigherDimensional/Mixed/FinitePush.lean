/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurvePush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModelGeometry
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Factorization

/-! # Composition on normalized arithmetic curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]

namespace CurveModel

variable (m : CurveModel T) (n : CurveModel Y) (f : T ⟶ Y) [IsFinite f]

/-- The finite pushforward with dominance supplied by dimension one. -/
def finitePush : m.Group →+ n.Group :=
  have := n.jacobson
  have := surjective_of_finite_curves f m.dimension n.dimension
  m.push n f

theorem continuous_finitePush : Continuous (m.finitePush n f) := by
  have := n.jacobson
  have := surjective_of_finite_curves f m.dimension n.dimension
  exact m.continuous_push n f

theorem finitePush_cycles (a : ZeroCycle T) :
    let := n.jacobson
    m.finitePush n f (m.cycles a) = n.cycles (ZeroCycle.push f a) := by
  intro jac
  have := surjective_of_finite_curves f m.dimension n.dimension
  exact m.push_cycles n f a

@[simp]
theorem finitePush_id : m.finitePush m (𝟙 T) = AddMonoidHom.id _ := by
  have := m.jacobson
  apply m.continuous_hom_ext (m.continuous_finitePush m _) continuous_id
  intro a
  rw [finitePush_cycles, ZeroCycle.push_id]
  rfl

theorem finitePush_comp {X : Scheme.{u}} [IsIntegral X] (l : CurveModel X)
    (g : Y ⟶ X) [IsFinite g] :
    m.finitePush l (f ≫ g) = (n.finitePush l g).comp (m.finitePush n f) := by
  have := n.jacobson
  have := l.jacobson
  apply m.continuous_hom_ext (h := (n.finitePush l g).comp (m.finitePush n f))
    (m.continuous_finitePush l _)
    ((n.continuous_finitePush l g).comp (m.continuous_finitePush n f))
  intro a
  rw [AddMonoidHom.comp_apply, finitePush_cycles, finitePush_cycles, finitePush_cycles,
    ZeroCycle.push_comp, AddMonoidHom.comp_apply]

/-- A change of curve model, even of the ambient number field, is
canonical and continuous in both directions. -/
def comparison (m' : CurveModel T) : m.Group ≃ₜ+ m'.Group where
  toFun := m.finitePush m' (𝟙 T)
  invFun := m'.finitePush m (𝟙 T)
  map_add' := map_add _
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← finitePush_comp]
    simp only [Category.id_comp, finitePush_id, AddMonoidHom.id_apply]
  right_inv x := by
    rw [← AddMonoidHom.comp_apply, ← finitePush_comp]
    simp only [Category.id_comp, finitePush_id, AddMonoidHom.id_apply]
  continuous_toFun := m.continuous_finitePush m' _
  continuous_invFun := m'.continuous_finitePush m _

@[simp]
theorem comparison_cycles (m' : CurveModel T) (a : ZeroCycle T) :
    m.comparison m' (m.cycles a) = m'.cycles a := by
  have := m'.jacobson
  change m.finitePush m' (𝟙 T) _ = _
  rw [finitePush_cycles, ZeroCycle.push_id, AddMonoidHom.id_apply]

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
