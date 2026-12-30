/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AlgebraicPoint
public import Nyll.SchemeTheory.Morphisms.RealAlgebraicPoint
public import Nyll.SchemeTheory.Morphisms.ArithmeticCurveModel

/-! # Detection of real splitting on horizontal curves -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

include p in
/-- Arbitrary real points can be tested using only finite horizontal
curve maps. The reduction goes through real algebraic points and
normalizations of their integral closures in the scheme. -/
theorem splitsAtRealPoints_iff_horizontal {Y : Scheme.{u}} (f : Y ⟶ X)
    [LocallyOfFiniteType f] :
    SplitsAtRealPoints f ↔
      ∀ {T : Scheme.{u}} [IsIntegral T] (K : Type u) [Field K] [NumberField K]
        (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
        (i : T ⟶ X) [IsFinite i] (x : Spec (.of (ULift.{u} ℂ)) ⟶ T),
        IsRealPoint x → ∀ y : Spec (.of (ULift.{u} ℂ)) ⟶ Y, y ≫ f = x ≫ i → IsRealPoint y := by
  constructor
  · intro h T hT K _ _ _ _ i hi x hx y hy
    apply h
    rw [hy]
    exact hx.comp i
  · intro h
    by_contra hn
    obtain ⟨y, a, hy, he⟩ := exists_nonreal_above_algebraic f (f ≫ p) hn
    have : CharZero (ULift.{u} RealSpecialization.AlgebraicReal) :=
      algebraicRealEmbedding.charZero
    have := algebraicReal_isAlgebraic.{u}
    obtain ⟨C, w, hw, _, hc, _⟩ := exists_algebraic_branch p a
    obtain ⟨K, k, hK, j, hj⟩ := C.base.exists_horizontal_open C.dimension_normalized.le hc
    refine hy (h K j C.inclusion _ (isRealPoint_algebraicRealEmbedding.comp w) y ?_)
    rw [Category.assoc, hw, he]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
