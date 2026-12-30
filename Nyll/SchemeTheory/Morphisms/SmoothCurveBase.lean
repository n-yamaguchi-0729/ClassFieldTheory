/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothCurve
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart
public import Nyll.SchemeTheory.Morphisms.QuasiFiniteImage
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts

/-! # A smooth projection to a curve on a nonempty open -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

private theorem smooth_curve_base_induction (n : ℕ) (p : X ⟶ Spec (.of k))
    [IsAffine X] [SmoothOfRelativeDimension (n + 1) p] :
    ∃ (V B : Scheme.{u}) (i : V ⟶ X) (d : B ⟶ Spec (.of k)) (g : V ⟶ B),
      IsIntegral V ∧ IsOpenImmersion i ∧ IsIntegral B ∧ IsAffine B ∧ IsCurve k d ∧
      Smooth d ∧ Smooth g ∧ IsSeparated g ∧ QuasiCompact g ∧ g ≫ d = i ≫ p := by
  induction n generalizing X with
  | zero =>
    have := SmoothOfRelativeDimension.isCurve p
    exact ⟨X, X, 𝟙 X, p, 𝟙 X, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, SmoothOfRelativeDimension.smooth 1 p,
      inferInstance, inferInstance, inferInstance, rfl⟩
  | succ n ih =>
    obtain ⟨Y, W, a, f, q, _, _, _, _, _, _, _, he, -⟩ :=
      exists_smooth_curve_chart p (n + 1) (genericPoint X)
    obtain ⟨V, B, i, d, g, _, _, _, _, _, _, _, _, _, hg⟩ := ih q
    have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    have : IsDominant f := ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty f)⟩
    have : IsDominant i := ⟨i.isOpenMap.isOpen_range.dense (Set.range_nonempty i)⟩
    obtain ⟨s, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (genericPoint Y) (genericPoint V)
      ((genericPoint_eq_of_isDominant f).trans (genericPoint_eq_of_isDominant i).symm)
    have : Nonempty ↥(pullback f i) := ⟨s⟩
    refine ⟨pullback f i, B, pullback.fst f i ≫ a, d, pullback.snd f i ≫ g,
      isIntegral_of_isOpenImmersion (pullback.fst f i), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [Category.assoc, hg, ← Category.assoc, ← pullback.condition, Category.assoc, he,
      Category.assoc]

/-- Positive dimension is necessary for a smooth projection to a curve.
No smoothness or normality is assumed on the original variety. -/
theorem exists_smooth_curve_base [PerfectField k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (hd : 0 < topologicalKrullDim X) :
    ∃ (V B : Scheme.{u}) (i : V ⟶ X) (d : B ⟶ Spec (.of k)) (g : V ⟶ B),
      IsIntegral V ∧ IsOpenImmersion i ∧ IsIntegral B ∧ IsAffine B ∧ IsCurve k d ∧
      Smooth d ∧ Smooth g ∧ IsSeparated g ∧ QuasiCompact g ∧ g ≫ d = i ≫ p := by
  obtain ⟨U, hu, hx, h⟩ := exists_isAffineOpen_mem_and_subset
    (p.genericPoint_mem_smoothLocus_of_perfectField (K := k))
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hu
  have := isIntegral_of_isOpenImmersion U.ι
  have : IsDominant U.ι := ⟨U.ι.isOpenMap.isOpen_range.dense (Set.range_nonempty U.ι)⟩
  have : Smooth (U.ι ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => h x.property
  obtain ⟨n, hs⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (U.ι ≫ p)
  cases n with
  | zero =>
    have := LocallyOfFiniteType.isLocallyNoetherian p
    rw [topologicalKrullDim_eq_of_dominant_quasiFinite p U.ι,
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ p) 0, Nat.cast_zero] at hd
    exact (lt_irrefl _ hd).elim
  | succ n =>
    obtain ⟨V, B, i, d, g, _, _, _, _, _, _, _, _, _, he⟩ :=
      smooth_curve_base_induction n (U.ι ≫ p)
    exact ⟨V, B, i ≫ U.ι, d, g, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      he.trans (Category.assoc _ _ _).symm⟩

end AlgebraicGeometry
