/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFactorUnique
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassDensity
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The map from an arbitrary finite smooth curve test

The normalization factorization makes the map canonical in the
original, possibly non-Hausdorff group. Density is used only within
a single smooth curve class group, where the topology is separated.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (c : Y ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (i : Y ⟶ X) [IsFinite i] (h : i ≫ p = c)

include h in
/-- Compute a test map through any normalized factorization. -/
theorem exists_fromTest :
    ∃ φ : CurveClasses c →+ Classes p, ∀ (C : ClosedCurve p) (f : Y ⟶ C.normalized) [IsFinite f],
      f ≫ C.inclusion = i → ∀ e : f ≫ C.base = c, ∀ a,
        φ a = fromCurve p C (curvePush c C.base f e a) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := IsNormalIntegral.isNormal Y
  have hd := IsCurve.topologicalKrullDim_eq_one (f := c)
  obtain ⟨C, f, hf, he⟩ := exists_normalized_factor p i hd
  have e : f ≫ C.base = c := by rw [← C.inclusion_base, ← Category.assoc, he, h]
  refine ⟨(fromCurve p C).comp (curvePush c C.base f e), ?_⟩
  intro D g hg hg' e' a
  have heq := C.eq_of_factors hd D f g (he.trans hg'.symm)
  subst D
  have heq := C.factor_unique hd f g (he.trans hg'.symm)
  subst g
  rfl

/-- The class map associated with a smooth integral curve finite over the scheme. -/
def fromTest : CurveClasses c →+ Classes p := (exists_fromTest p c i h).choose

theorem fromTest_factor (C : ClosedCurve p) (f : Y ⟶ C.normalized) [IsFinite f]
    (hf : f ≫ C.inclusion = i) (e : f ≫ C.base = c) (a : CurveClasses c) :
    fromTest p c i h a = fromCurve p C (curvePush c C.base f e a) :=
  (exists_fromTest p c i h).choose_spec C f hf e a

/-- A normalized factorization and the formula for the whole homomorphism. -/
theorem fromTest_eq_comp :
    ∃ (C : ClosedCurve p) (f : Y ⟶ C.normalized) (_ : IsFinite f)
      (_ : f ≫ C.inclusion = i) (e : f ≫ C.base = c),
      fromTest p c i h = (fromCurve p C).comp (curvePush c C.base f e) := by
  have : SmoothOfRelativeDimension 1 (i ≫ p) := by rw [h]; infer_instance
  obtain ⟨C, f, hf, he⟩ := exists_smooth_curve_factor p i
  have e : f ≫ C.base = c := by rw [← C.inclusion_base, ← Category.assoc, he, h]
  exact ⟨C, f, hf, he, e, AddMonoidHom.ext (fromTest_factor p c i h C f he e)⟩

theorem continuous_fromTest : Continuous (fromTest p c i h) := by
  obtain ⟨C, f, _, _, e, he⟩ := fromTest_eq_comp p c i h
  rw [he]
  exact (continuous_fromCurve p C).comp (continuous_curvePush c C.base f e)

theorem fromTest_cycles (a : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace p
    fromTest p c i h (curveCycles c a) = cycles p (ZeroCycle.push i a) := by
  intro jac
  obtain ⟨C, f, _, hf, e, he⟩ := fromTest_eq_comp p c i h
  have := LocallyOfFiniteType.jacobsonSpace C.base
  have hp := DFunLike.congr_fun (ZeroCycle.push_comp f C.inclusion) a
  subst i
  rw [AddMonoidHom.comp_apply] at hp
  rw [he, AddMonoidHom.comp_apply, curvePush_cycles, fromCurve_cycles, hp]

theorem fromTest_point (x : closedPoints Y) :
    let := LocallyOfFiniteType.jacobsonSpace p
    fromTest p c i h (curvePoint c x) =
      i.residueDegree x.val • cycles p (ZeroCycle.point (i.onClosedPoints x)) := by
  intro jac
  rw [← curveCycles_point, fromTest_cycles, ZeroCycle.push_point, map_nsmul]

theorem degree_fromTest (a : CurveClasses c) :
    degree p (fromTest p c i h a) = curveDegree c a := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have he : (degree p).comp (fromTest p c i h) = curveDegree c := by
    apply curve_hom_ext c ((continuous_degree p).comp (continuous_fromTest p c i h))
      (continuous_curveDegree c)
    intro b
    rw [AddMonoidHom.comp_apply, fromTest_cycles, degree_cycles]
    have he := DFunLike.congr_fun (ZeroCycle.degree_push i p) b
    rw [h, ← curveDegree_cycles c] at he
    exact he
  exact DFunLike.congr_fun he a

end HigherDimensionalClassFieldTheory.Wiesend
