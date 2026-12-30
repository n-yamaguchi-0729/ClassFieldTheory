/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperBoundary
public import Nyll.SchemeTheory.Cycles.Zero.IntegerNorm

/-! # Arithmetic Chow groups of normal curves in local coordinates -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open Stacks.Chow

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] (m : CurveModel X)

include p in
/-- Norms carry all missing local factors into the corresponding boundary.
The proof uses the full norm formula for principal divisors. -/
theorem CurveModel.finitePush_mem_boundary {T : Scheme.{u}} [IsIntegral T]
    (n : CurveModel T) (i : T ⟶ X) [IsFinite i] {a : n.Group} (ha : a ∈ n.boundary) :
    n.finitePush m i a ∈ m.boundary := by
  have := m.jacobson
  have := surjective_of_finite_curves i n.dimension m.dimension
  let q := QuotientAddGroup.mk' m.boundary
  have := QuotientAddGroup.discreteTopology m.isOpen_boundary
  obtain ⟨g, hc, hk, he⟩ := n.exists_lift_mod_boundary (i ≫ p)
    (q.comp (m.cycles.comp (ZeroCycle.push i))) (by
      intro f hf
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      apply (m.cycles_mem_boundary_iff p _).mpr
      let := (dominantFunctionFieldMap i).toAlgebra
      exact ⟨Algebra.norm X.functionField f,
        ((isUnit_iff_ne_zero.mpr hf).map (Algebra.norm X.functionField)).ne_zero,
        ZeroCycle.push_integerPrincipal p m.dimension i n.dimension f hf⟩)
  have h : q.comp (n.finitePush m i) = g := by
    apply n.continuous_hom_ext
      (QuotientAddGroup.continuous_mk.comp (n.continuous_finitePush m i)) hc
    intro d
    rw [AddMonoidHom.comp_apply, n.finitePush_cycles, he]
    rfl
  exact (QuotientAddGroup.eq_zero_iff _).mp ((DFunLike.congr_fun h a).trans (hk ha))

variable [IsSeparated p]

theorem curveEquiv_fromCurve (C : ClosedCurve p) (a : C.model.Group) :
    curveEquiv p m (fromCurve p C a) = C.model.finitePush m C.inclusion a := by
  apply (curveEquiv p m).symm.injective
  rw [ContinuousAddEquiv.symm_apply_apply, curveEquiv_symm, ← AddMonoidHom.comp_apply,
    ← fromTest_comp p m (𝟙 X) C.model C.inclusion]
  simp only [Category.comp_id, fromTest_inclusion]

theorem curveEquiv_mem_boundary_iff (a : Classes p) :
    curveEquiv p m a ∈ m.boundary ↔ a ∈ boundary p := by
  constructor
  · intro ha
    have hh := fromTest_mem_boundary p m (𝟙 X) ha
    rwa [← curveEquiv_symm, ContinuousAddEquiv.symm_apply_apply] at hh
  · have he : boundary p ≤ m.boundary.comap (curveEquiv p m).toAddEquiv.toAddMonoidHom := by
      apply iSup_le
      intro C
      rintro _ ⟨b, hb, rfl⟩
      change curveEquiv p m (fromCurve p C b) ∈ m.boundary
      rw [curveEquiv_fromCurve]
      exact CurveModel.finitePush_mem_boundary p m C.model C.inclusion hb
    exact fun ha => he ha

/-- The map from a single curve group to ordinary classes of zero-cycles. -/
def curveToChow : m.Group →+ IntegerChowZero p :=
  (toChowZero p).comp (curveEquiv p m).symm.toAddEquiv.toAddMonoidHom

theorem curveToChow_surjective : Function.Surjective (curveToChow p m) :=
  (toChowZero_surjective p).comp (curveEquiv p m).symm.surjective

theorem curveToChow_ker : (curveToChow p m).ker = m.boundary := by
  ext a
  change (curveEquiv p m).symm a ∈ (toChowZero p).ker ↔ _
  rw [toChowZero_ker, ← curveEquiv_mem_boundary_iff p m, ContinuousAddEquiv.apply_symm_apply]

@[simp]
theorem curveToChow_cycles (d : ZeroCycle X) :
    curveToChow p m (m.cycles d) = IntegerChowZero.classOf p d := by
  change toChowZero p ((curveEquiv p m).symm _) = _
  rw [← curveEquiv_cycles p m, ContinuousAddEquiv.symm_apply_apply, toChowZero_cycles]

/-- Rational triviality on a normal curve is equivalent to being a
single principal divisor. -/
theorem integer_classOf_eq_zero_iff (d : ZeroCycle X) :
    IntegerChowZero.classOf p d = 0 ↔
      ∃ f : X.functionField, f ≠ 0 ∧ d = ZeroCycle.integerPrincipal p m.dimension f := by
  rw [← curveToChow_cycles p m, ← AddMonoidHom.mem_ker, curveToChow_ker,
    m.cycles_mem_boundary_iff p]

/-- Discrete presentation by the local boundary in the chosen model. -/
def curveChowEquiv : (m.Group ⧸ m.boundary) ≃+ IntegerChowZero p :=
  QuotientAddGroup.liftEquiv _ (curveToChow_surjective p m) (curveToChow_ker p m).symm

@[simp]
theorem curveChowEquiv_mk (a : m.Group) :
    curveChowEquiv p m (QuotientAddGroup.mk a) = curveToChow p m a := rfl

@[simp]
theorem curveChowEquiv_symm_classOf (d : ZeroCycle X) :
    (curveChowEquiv p m).symm (IntegerChowZero.classOf p d) =
      QuotientAddGroup.mk (m.cycles d) :=
  (curveChowEquiv p m).symm_apply_eq.mpr (curveToChow_cycles p m d).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
