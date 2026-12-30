/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.HenselianFrobeniusBound
public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.TrivializingCover
public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
public import Nyll.SchemeTheory.Morphisms.DominantPointPullback

/-! # Finite monodromy bounds on a nonempty open of a pencil -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace AlgebraicGeometry.PointedCurveFibration

open HigherDimensionalClassFieldTheory

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Choose a closed point after the first shrinking, then lift its
Frobenius to a group on the generic fibre. The resulting comparison
concerns a fibre of the original pencil. -/
theorem exists_generic_frobenius_lift :
    ∃ (K : Type u) (_ : Field K) (w : Spec (.of K) ⟶ F.W) (_ : IsDominant w)
      (Y : Scheme.{u}) (q : Y ⟶ Spec (.of K)) (i : Y ⟶ F.Y) (d : ℕ),
      IsPullback i q F.π w ∧ HasGeometricFrobeniusLift.{u, v} q ℓ d := by
  obtain ⟨U, hU, ha, V, hV, h⟩ := F.exists_trivializing_cover ℓ
  let F' := F.restrict U hU ha
  have := F.integralBase
  have := F'.integral
  have := F'.integralBase
  have := F'.isNormalIntegral
  have := F'.smoothBase
  have : Smooth F'.toBase := SmoothOfRelativeDimension.smooth 1 F'.toBase
  have := LocallyOfFiniteType.jacobsonSpace F'.toBase
  obtain ⟨a, _, ha'⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := F'.W))
    isClosed_univ.isLocallyClosed
  have : Finite (F'.W.residueField a) := F'.toBase.finite_residueField_of_closed ⟨a, ha'⟩
  have := F'.smooth
  have := F'.connectedFibres
  have : IsProper F'.π := isProper_of_isProjectiveMorphism F'.π F'.projective
  obtain ⟨K, _, w, _, Y, q, i, d, hi, hl⟩ :=
    Curves.exists_frobenius_lift_over_generic_point.{u, v} F'.π V ℓ h a
  let j : F'.W ⟶ F.W := U.ι
  have : IsDominant j := AlgebraicGeometry.Opens.isDominant_ι (U.isOpen.dense hU)
  exact ⟨K, inferInstance, w ≫ j, inferInstance, Y, q, i ≫ Limits.pullback.snd U.ι F.π,
    d, hi.paste_horiz (IsPullback.of_hasPullback U.ι F.π).flip, hl⟩

/-- A suitable finite quotient of the fundamental group of a nonempty
open of the parameter space controls the exponent of all invariant
primary characters on the indicated Frobenius class. The open need
not contain the closed point used to find the bound. -/
theorem exists_frobenius_bound_quotient :
    ∃ (U : F.W.Opens) (hU : (U : Set F.W).Nonempty) (ha : IsAffineOpen U),
      let F' := F.restrict U hU ha
      let := F'.integralBase
      ∃ d : ℕ, ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (b : Spec (.of Ω) ⟶ F'.W),
        HasFrobeniusBoundQuotient.{u, v} F'.π b ℓ d := by
  obtain ⟨K, _, w, _, Y, q, i, d, hi, hl⟩ := exists_generic_frobenius_lift.{u, v} F ℓ
  obtain ⟨U, hU, ha, V, hV, h⟩ := F.exists_trivializing_cover (ℓ ^ (d + 1))
  let F' := F.restrict U hU ha
  have : Nonempty U.toScheme := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨t, i', _, _, hi'⟩ := exists_pullback_lift_of_dominant_point F.π w q i hi U.ι
  have := F'.integralBase
  have := F'.integral
  have := F'.smooth
  have := F'.connectedFibres
  have := F'.fibres
  have : Smooth F'.π := SmoothOfRelativeDimension.smooth 1 F'.π
  have : IsProper F'.π := isProper_of_isProjectiveMorphism F'.π F'.projective
  refine ⟨U, hU, ha, d, ?_⟩
  intro Ω _ _ b
  exact hasFrobeniusBoundQuotient_of_arithmetic_lift F'.π F'.σ F'.section_comp b V ℓ d
    h t q i' hi' hl

end AlgebraicGeometry.PointedCurveFibration
