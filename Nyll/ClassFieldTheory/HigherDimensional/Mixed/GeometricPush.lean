/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Pushforward

/-! # Norm compatibility before passing to the separated quotient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]

theorem geometricEquiv_fromTest {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T)
    (d : T ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (i : T ⟶ X) [IsFinite i] (h : i ≫ c = d)
    (e : m.Group ≃ₜ+ CurveClasses d) (he : ∀ b, e (m.cycles b) = curveCycles d b)
    (a : m.Group) :
    geometricEquiv p c (fromTest p m i a) = Wiesend.fromTest c d i h (e a) := by
  obtain ⟨D, f, _, hf, hd, hD⟩ := Wiesend.fromTest_eq_comp c d i h
  let C := (geometricIndex p c).symm D
  have := LocallyOfFiniteType.jacobsonSpace D.base
  let g : T ⟶ C.normalized := f
  have : IsFinite g := inferInstanceAs (IsFinite f)
  have h₁ := (summandEquiv p c C).continuous.comp (m.continuous_finitePush C.model g)
  have h₂ := (continuous_curvePush d D.base f hd).comp e.continuous
  let l : CurveModel D.normalized := C.model
  have : T2Space (CurveClasses ((geometricIndex p c) C).base) :=
    T2Space.of_injective_continuous (l.geometricEquiv D.base).injective
      (l.geometricEquiv D.base).continuous
  have hh : (fun b ↦ summandEquiv p c C (m.finitePush C.model g b)) =
      fun b ↦ curvePush d D.base f hd (e b) := by
    apply m.cycles_dense.equalizer h₁ h₂
    funext b
    change summandEquiv p c C (m.finitePush C.model g (m.cycles b)) =
      curvePush d D.base f hd (e (m.cycles b))
    rw [CurveModel.finitePush_cycles, summandEquiv_cycles, he, curvePush_cycles]
    rfl
  rw [fromTest_factor p m i C g hf, geometricEquiv_fromCurve, hD, AddMonoidHom.comp_apply]
  exact congrArg (Wiesend.fromCurve c D) (congr_fun hh a)

variable {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (d : Y ⟶ Spec (.of k)) [LocallyOfFiniteType d] [QuasiCompact d] [IsSeparated d]
    (f : X ⟶ Y) [IsFinite f] (hf : f ≫ d = c)

/-- In particular this identifies norms for all finite étale covers. -/
theorem geometricEquiv_push (a : Classes p) :
    geometricEquiv q d (push p q f a) = Wiesend.push c d f hf (geometricEquiv p c a) := by
  have := q.arithmetic_jacobson
  have he : (geometricEquiv q d).toAddEquiv.toAddMonoidHom.comp (push p q f) =
      (Wiesend.push c d f hf).comp (geometricEquiv p c).toAddEquiv.toAddMonoidHom := by
    apply hom_ext p
    · intro b
      change geometricEquiv q d (push p q f (cycles p b)) =
        Wiesend.push c d f hf (geometricEquiv p c (cycles p b))
      rw [push_cycles, geometricEquiv_cycles, geometricEquiv_cycles, Wiesend.push_cycles]
    intro C b
    change geometricEquiv q d (push p q f (fromCurve p C b)) =
      Wiesend.push c d f hf (geometricEquiv p c (fromCurve p C b))
    rw [push_fromCurve, geometricEquiv_fromCurve, Wiesend.push_fromCurve]
    let D := geometricIndex p c C
    exact geometricEquiv_fromTest q d (T := D.normalized) C.model D.base (D.inclusion ≫ f)
      (imageCurve_base c d f hf D) (summandEquiv p c C) (summandEquiv_cycles p c C) b
  exact DFunLike.congr_fun he a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
