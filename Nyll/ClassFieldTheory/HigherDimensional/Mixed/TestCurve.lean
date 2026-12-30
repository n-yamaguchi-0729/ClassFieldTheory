/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FinitePush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Classes

/-! # Arbitrary finite curve tests in the normalized presentation -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T) (i : T ⟶ X) [IsFinite i]

/-- Independence of the finite normalization factorization. -/
theorem exists_fromTest :
    ∃ φ : m.Group →+ Classes p, ∀ (C : ClosedCurve p) (f : T ⟶ C.normalized) [IsFinite f],
      f ≫ C.inclusion = i → ∀ a, φ a = fromCurve p C (m.finitePush C.model f a) := by
  have := m.normal
  obtain ⟨C, f, _, he⟩ := exists_normalized_factor p i m.dimension
  refine ⟨(fromCurve p C).comp (m.finitePush C.model f), ?_⟩
  intro D g hg hg' a
  have heq := C.eq_of_factors m.dimension D f g (he.trans hg'.symm)
  subst D
  have heq := C.factor_unique m.dimension f g (he.trans hg'.symm)
  subst g
  rfl

/-- The class map associated to a finite morphism from a test curve. -/
def fromTest : m.Group →+ Classes p := (exists_fromTest p m i).choose

theorem fromTest_factor (C : ClosedCurve p) (f : T ⟶ C.normalized) [IsFinite f]
    (hf : f ≫ C.inclusion = i) (a : m.Group) :
    fromTest p m i a = fromCurve p C (m.finitePush C.model f a) :=
  (exists_fromTest p m i).choose_spec C f hf a

theorem fromTest_eq_comp :
    ∃ (C : ClosedCurve p) (f : T ⟶ C.normalized) (_ : IsFinite f),
      f ≫ C.inclusion = i ∧ fromTest p m i = (fromCurve p C).comp (m.finitePush C.model f) := by
  have := m.normal
  obtain ⟨C, f, hf, he⟩ := exists_normalized_factor p i m.dimension
  exact ⟨C, f, hf, he, AddMonoidHom.ext (fromTest_factor p m i C f he)⟩

theorem continuous_fromTest : Continuous (fromTest p m i) := by
  obtain ⟨C, f, _, _, he⟩ := fromTest_eq_comp p m i
  rw [he]
  exact (continuous_fromCurve p C).comp (m.continuous_finitePush C.model f)

theorem fromTest_cycles (a : ZeroCycle T) :
    let := p.arithmetic_jacobson
    fromTest p m i (m.cycles a) = cycles p (ZeroCycle.push i a) := by
  intro jac
  obtain ⟨C, f, _, hf, he⟩ := fromTest_eq_comp p m i
  have := C.model.jacobson
  have hp := DFunLike.congr_fun (ZeroCycle.push_comp f C.inclusion) a
  subst i
  rw [AddMonoidHom.comp_apply] at hp
  rw [he, AddMonoidHom.comp_apply, CurveModel.finitePush_cycles, fromCurve_cycles, hp]

@[simp]
theorem fromTest_inclusion (C : ClosedCurve p) :
    fromTest p C.model C.inclusion = fromCurve p C := by
  ext a
  rw [fromTest_factor _ _ _ C (𝟙 _) (Category.id_comp _), CurveModel.finitePush_id,
    AddMonoidHom.id_apply]

theorem fromTest_comp {Y : Scheme.{u}} [IsIntegral Y] (n : CurveModel Y)
    (j : Y ⟶ T) [IsFinite j] :
    fromTest p n (j ≫ i) = (fromTest p m i).comp (n.finitePush m j) := by
  obtain ⟨C, f, _, hf, he⟩ := fromTest_eq_comp p m i
  have h : (j ≫ f) ≫ C.inclusion = j ≫ i := by rw [Category.assoc, hf]
  ext a
  rw [fromTest_factor p n _ C _ h, CurveModel.finitePush_comp n m j C.model f,
    he, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
