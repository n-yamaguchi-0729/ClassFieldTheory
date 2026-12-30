/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFamilyTest
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FrobeniusPower
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormIndex
import Nyll.SchemeTheory.Morphisms.OpenCurveReduction

/-! # Dimension induction for characters of smooth varieties -/

public section

universe u v

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes p →+ T) (hθ : Continuous θ) (h : OpenFamilyStep p θ)

include ht hθ h

omit [IsIntegral X] in
/-- Induct on the dimension of the test scheme, not the dimension of
its image. This permits changes of base and purely inseparable maps. -/
theorem OpenFamilyStep.tests (n : ℕ) : AffineTests p θ n := by
  let := Fintype.ofFinite k
  induction n with
  | zero =>
    intro B _ _ q _ a ha
    have : Smooth q := SmoothOfRelativeDimension.smooth 0 q
    have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
    have := LocallyOfFiniteType.of_comp this
    have hp := projective_of_nonpositive_dim q (by
      rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension q 0, Nat.cast_zero])
    have := isProper_of_isProjectiveMorphism q hp
    let z := B.algClosedPointHom (Classical.arbitrary B)
    apply interpolates_of_mapClasses p q a ha ht θ hθ
    exact Interpolates.etaleTrivial q
      ((projective_geometricSequence q z hp).openCorrespondence.interpolates ht _
        (hθ.comp (continuous_mapClasses q p a ha)))
  | succ n ih =>
    intro B _ _ q _ a ha
    have : Smooth q := SmoothOfRelativeDimension.smooth (n + 1) q
    have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
    have := LocallyOfFiniteType.of_comp this
    obtain ⟨E, A, Y, S, e, v, j, f, r, b, m, _, _, _, _, _, _, _, _, _, _, _, hb, he⟩ :=
      exists_open_curve_reduction q n
    have hi : (b ≫ a) ≫ p = j ≫ f ≫ r := by rw [Category.assoc, ha, hb]
    have hu := OpenFamilyStep.family p ht θ hθ h ih r f j (b ≫ a) hi
    apply interpolates_of_etale_test p ht θ hθ q a ha e
    apply Interpolates.of_frobeniusPower p (e ≫ q) (e ≫ a) (n := m)
    rw [← Category.assoc, Scheme.Hom.frobeniusPower_naturality, ← he, Category.assoc]
    exact hu.comp v

/-- Testing pointed open families with trivial section values is
sufficient for interpolation on every smooth integral variety. -/
theorem OpenFamilyStep.interpolates : Interpolates p θ (𝟙 X) := by
  obtain ⟨U, _, hu, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd p (Classical.arbitrary X)
  have : IsAffine U.toScheme := hu
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (U.ι ≫ p)
  exact interpolates_of_etale p ht θ hθ U.ι (h.tests p ht θ hθ n (U.ι ≫ p) U.ι rfl)

end HigherDimensionalClassFieldTheory.Wiesend
