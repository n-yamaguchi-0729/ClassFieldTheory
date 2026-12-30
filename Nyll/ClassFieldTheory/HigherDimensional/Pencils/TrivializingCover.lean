/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibres
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveRestriction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CurveFamilyTrivialization

/-! # A single Galois cover trivializing bounded geometric characters on a pencil -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry.PointedCurveFibration

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p)

/-- A single Galois cover after restriction to a nonempty affine open
trivializes all bounded geometric abelian quotients of all fibres. -/
theorem exists_trivializing_cover (n : ℕ) [NeZero n] :
    ∃ (U : F.W.Opens) (hU : (U : Set F.W).Nonempty) (ha : IsAffineOpen U),
      let F' := F.restrict U hU ha
      let := F'.integral
      ∃ V : FiniteEtale F'.Y, IsGalois V ∧ ∀ t : GeometricPoint F'.W,
        TrivializesAbelianQuotients
          ((FiniteEtale.pullback (Limits.pullback.fst F'.π t.hom)).obj V) n := by
  have := F.integralBase
  have := F.smooth
  have := F.connectedFibres
  have : IsProper F.π := isProper_of_isProjectiveMorphism F.π F.projective
  obtain ⟨U, hU, ha, _, V, hV, h⟩ := exists_uniform_trivializer_of_proper_smooth_curve F.π n
  exact ⟨U, ⟨genericPoint F.W, hU⟩, ha, V, hV, h⟩

end AlgebraicGeometry.PointedCurveFibration
