/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FiniteDetection
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ContractedCurve
import Nyll.SchemeTheory.Morphisms.CurveImage

/-! # Transport of Wiesend classes and characters by morphisms over a finite field -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hf : f ≫ q = p)

include hf in
omit [LocallyOfFiniteType p] in
/-- A transfer on each curve either kills degree zero or factors through
the normalization of its image. -/
theorem exists_curve_transfer (C : ClosedCurve p) :
    let := LocallyOfFiniteType.jacobsonSpace q
    ∃ g : CurveClasses C.base →+ Classes q, Continuous g ∧
      ((curveDegree C.base).ker ≤ g.ker ∨
        ∃ (D : ClosedCurve q) (i : C.normalized ⟶ D.normalized) (_ : LocallyOfFiniteType i)
          (hi : i ≫ D.base = C.base), g = (fromCurve q D).comp (curvePush C.base D.base i hi)) ∧
      ∀ a, g (curveCycles C.base a) = cycles q (ZeroCycle.push (C.inclusion ≫ f) a) := by
  intro jac
  have hd := (inferInstance : IsCurve k C.base).topologicalKrullDim_eq_one
  by_cases h : (Set.range (C.inclusion ≫ f)).Subsingleton
  · obtain ⟨g, hg, hk, he⟩ :=
      exists_contracted_transfer C.base q (C.inclusion ≫ f) (imageCurve_base p q f hf C) h
    exact ⟨g, hg, Or.inl hk, he⟩
  have := LocallyOfFiniteType.isLocallyNoetherian C.base
  have := QuasiCompact.compactSpace_of_compactSpace C.base
  have : IsNoetherian C.normalized := ⟨⟩
  have := (C.inclusion ≫ f).locallyQuasiFinite_of_nonconstant_curve hd.le h
  obtain ⟨D, i, hi⟩ := exists_normalized_closure q (C.inclusion ≫ f) hd
  have : LocallyOfFiniteType (i ≫ D.inclusion) := by rw [hi]; infer_instance
  have := locallyOfFiniteType_of_comp i D.inclusion
  have hb : i ≫ D.base = C.base := by
    rw [← D.inclusion_base, ← Category.assoc, hi, Category.assoc, hf, C.inclusion_base]
  refine ⟨(fromCurve q D).comp (curvePush C.base D.base i hb),
    (continuous_fromCurve q D).comp (continuous_curvePush _ _ _ _),
    Or.inr ⟨D, i, inferInstance, hb, rfl⟩, ?_⟩
  intro a
  have := LocallyOfFiniteType.jacobsonSpace D.base
  have hpush {u v : C.normalized ⟶ Y} [LocallyOfFiniteType u] [LocallyOfFiniteType v]
      (hu : u = v) : ZeroCycle.push u = ZeroCycle.push v := by subst v; rfl
  rw [AddMonoidHom.comp_apply, curvePush_cycles, fromCurve_cycles, ← hpush hi,
    ZeroCycle.push_comp]
  rfl

include hf in
/-- Extend by the normalized closure on nonconstant curves and by
relative degree on curves contracted to a point. -/
theorem exists_mapClasses :
    let := LocallyOfFiniteType.jacobsonSpace q
    ∃ g : Classes p →+ Classes q, Continuous g ∧
      ∀ a, g (cycles p a) = cycles q (ZeroCycle.push f a) := by
  intro jac
  have := LocallyOfFiniteType.jacobsonSpace p
  choose t ht _ h using exists_curve_transfer p q f hf
  obtain ⟨g, ⟨hc, he, -⟩, -⟩ :=
    existsUnique_lift p ((cycles q).comp (ZeroCycle.push f)) t ht (by
      intro C x
      rw [← curveCycles_point, h, ZeroCycle.push_comp, AddMonoidHom.comp_apply]
      rfl)
  exact ⟨g, hc, he⟩

/-- A continuous extension of the pushforward on closed points. Its
composites into Hausdorff groups are independent of the choice of lifts. -/
def mapClasses : Classes p →+ Classes q :=
  let := LocallyOfFiniteType.jacobsonSpace q
  (exists_mapClasses p q f hf).choose

theorem continuous_mapClasses : Continuous (mapClasses p q f hf) :=
  (exists_mapClasses p q f hf).choose_spec.1

theorem mapClasses_cycles (a : ZeroCycle X) :
    let := LocallyOfFiniteType.jacobsonSpace q
    mapClasses p q f hf (cycles p a) = cycles q (ZeroCycle.push f a) :=
  (exists_mapClasses p q f hf).choose_spec.2 a

theorem mapClasses_fieldClass [IsSeparated p] {E : Type u} [Field E] [Finite E]
    (x : Spec (.of E) ⟶ X) :
    mapClasses p q f hf (fieldClass p x) = fieldClass q (x ≫ f) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  have := ZeroCycle.isFinite_fieldPoint p x
  simp only [fieldClass, mapClasses_cycles, ZeroCycle.fieldPoint_comp]

end HigherDimensionalClassFieldTheory.Wiesend
