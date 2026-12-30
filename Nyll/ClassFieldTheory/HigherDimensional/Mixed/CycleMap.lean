/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Pushforward
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ContractedCurve
import Nyll.SchemeTheory.Morphisms.CurveQuasiFinite

/-! # Transfer of classes for arbitrary morphisms of arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [LocallyOfFiniteType f]

omit [LocallyOfFiniteType p] in
/-- On a non-constant branch the pushforward uses the actual field norm
into the normalized image curve. -/
theorem exists_curve_transfer (C : ClosedCurve p) :
    let := q.arithmetic_jacobson
    ∃ t : C.model.Group →+ Classes q, Continuous t ∧
      ∀ a, t (C.model.cycles a) = cycles q (ZeroCycle.push (C.inclusion ≫ f) a) := by
  intro jac
  let i := C.inclusion ≫ f
  by_cases h : IsClosed ({i (genericPoint C.normalized)} : Set Y)
  · exact exists_contracted_transfer C.model q i h
  have := C.base.arithmetic_noetherian
  have := locallyQuasiFinite_of_dim_le_one i C.dimension_normalized.le h
  obtain ⟨D, j, hd, hl, he⟩ := exists_normalized_closure C.model q i
  have := D.model.jacobson
  refine ⟨(fromCurve q D).comp (C.model.push D.model j),
    (continuous_fromCurve q D).comp (C.model.continuous_push D.model j), ?_⟩
  intro a
  have hpush {u v : C.normalized ⟶ Y} [LocallyOfFiniteType u] [LocallyOfFiniteType v]
      (hu : u = v) : ZeroCycle.push u = ZeroCycle.push v := by subst v; rfl
  rw [AddMonoidHom.comp_apply, CurveModel.push_cycles, fromCurve_cycles, ← hpush he,
    ZeroCycle.push_comp]
  rfl

theorem exists_mapClasses :
    let := q.arithmetic_jacobson
    ∃ g : Classes p →+ Classes q, Continuous g ∧
      ∀ a, g (cycles p a) = cycles q (ZeroCycle.push f a) := by
  intro jac
  have := p.arithmetic_jacobson
  choose t ht h using exists_curve_transfer p q f
  obtain ⟨g, ⟨hc, he, -⟩, -⟩ :=
    existsUnique_lift p ((cycles q).comp (ZeroCycle.push f)) t ht (by
      intro C x
      rw [branch, h, ZeroCycle.push_comp, AddMonoidHom.comp_apply]
      rfl)
  exact ⟨g, hc, he⟩

/-- A continuous transfer for arbitrary morphisms. After composing
with any continuous map to a Hausdorff group it is independent of choices. -/
def mapClasses : Classes p →+ Classes q := (exists_mapClasses p q f).choose

theorem continuous_mapClasses : Continuous (mapClasses p q f) :=
  (exists_mapClasses p q f).choose_spec.1

theorem mapClasses_cycles (a : ZeroCycle X) :
    let := q.arithmetic_jacobson
    mapClasses p q f (cycles p a) = cycles q (ZeroCycle.push f a) :=
  (exists_mapClasses p q f).choose_spec.2 a

theorem reciprocity_mapClasses [IsIntegral X] [IsIntegral Y] {Ω Ω' : Type u}
    [Field Ω] [IsSepClosed Ω]
    [Field Ω'] [IsSepClosed Ω'] (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)
    (a : Classes p) :
    abelianFundamentalGroupHom z f y (reciprocity p z a).toMul =
      (reciprocity q y (mapClasses p q f a)).toMul := by
  let θ := abelianFundamentalGroupHom z f y
  have := q.arithmetic_jacobson
  have he : (fun b ↦ θ (reciprocity p z b).toMul) =
      (fun b ↦ (reciprocity q y (mapClasses p q f b)).toMul) := by
    apply (cycles_dense p).equalizer
      (θ.continuous.comp (continuous_reciprocity p z))
      ((continuous_reciprocity q y).comp (continuous_mapClasses p q f))
    funext b
    change θ (reciprocity p z (cycles p b)).toMul =
      (reciprocity q y (mapClasses p q f (cycles p b))).toMul
    rw [mapClasses_cycles, reciprocity_cycles, reciprocity_cycles]
    exact artin_push p z q y f b
  exact congr_fun he a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
