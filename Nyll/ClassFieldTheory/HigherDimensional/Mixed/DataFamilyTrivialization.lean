/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataVerticalCover
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataFamilyBound
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEtaleDescent
public import Nyll.SchemeTheory.Morphisms.ArithmeticSplitBoundary
import Nyll.EtaleFundamentalGroups.GeometricFiber.CurveFamilyTrivialization

/-! # Realization of bounded and fibrewise unramified covering data -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A : Scheme.{u}} [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A} (h : IsCoveringDatum (j ≫ f ≫ r) D)
    (hS : IsRegular S) {n : ℕ} [NeZero n] (hn : D.Exponent n)
    (hu : ∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreLabel f j D w 1)

include hs h hS hn hu in
theorem IsCoveringDatum.of_trivial_section (ht : (D.pull s).Trivial) : D.Realizable := by
  obtain ⟨U, hU, ha, _, W, _, hw⟩ :=
    AlgebraicGeometry.FiniteEtale.exists_uniform_trivializer_of_proper_smooth_curve f n
  have : IsAffine U.toScheme := ha
  have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  let d := pullback.fst U.ι f
  let i := pullback.snd U.ι f
  let m := pullback.snd j i
  let a := pullback.fst j i
  obtain ⟨_, _, t, ht₁, ht₂⟩ := exists_integral_pointed_lift f j
    (IsPullback.of_hasPullback U.ι f).flip (U.ι ≫ s)
    (by rw [Category.assoc, hs, Category.comp_id])
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have := isNormal_of_isRegular _ (isRegular_of_smooth d inferInstance (hS.restrict U))
  have hta : t ≫ a = U.ι ≫ s := ht₂
  have ht' : ((D.pull a).pull t).Trivial := by
    rw [SplittingRule.pull_comp, hta, ← SplittingRule.pull_comp]
    exact fun w => ht (w ≫ U.ι)
  obtain ⟨B, e, _, _, _, he⟩ := exists_data_vertical_cover (U.ι ≫ r) d m t ht₁ n W hw
    (SplittingRule.HasPoints.pull h.points a) ht' (SplittingRule.Exponent.pull hn a)
    (fun w => FibreLabel.change r f j (IsPullback.of_hasPullback U.ι f).flip
      (IsPullback.of_hasPullback j i) w (hu _))
  rw [SplittingRule.pull_comp] at he
  exact h.realizable_of_etale (isRegular_of_smooth (j ≫ f) inferInstance hS) (e ≫ a) he

include hs h hS hn hu in
/-- Bounded unramified fibre labels and a realizable section suffice. -/
theorem IsCoveringDatum.of_unramified_family (ht : (D.pull s).Realizable) :
    D.Realizable := by
  have := isNormal_of_isRegular S hS
  obtain ⟨B, b, _, _, hb⟩ := exists_trivializing_cover ht
  let d := pullback.snd f b
  let i := pullback.fst f b
  let m := pullback.snd j i
  let a := pullback.fst j i
  obtain ⟨_, _, t, ht₁, ht₂⟩ := exists_integral_pointed_lift f j
    (IsPullback.of_hasPullback f b) (b ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  refine h.of_realizable_pull (isRegular_of_smooth (j ≫ f) inferInstance hS) a ?_
  have hta : t ≫ a = b ≫ s := ht₂
  apply (h.pull (m ≫ d ≫ b ≫ r) a).of_trivial_section (b ≫ r) d m t ht₁
    (isRegular_of_smooth b inferInstance hS) (SplittingRule.Exponent.pull hn a)
    (fun w => FibreLabel.change r f j (IsPullback.of_hasPullback f b)
      (IsPullback.of_hasPullback j i) w (hu _))
  rwa [SplittingRule.pull_comp, hta, ← SplittingRule.pull_comp]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
