/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEtaleDescent
public import Nyll.EtaleFundamentalGroups.CoveringData.RuleFrobenius
public import Nyll.SchemeTheory.Morphisms.SmoothOpenModel
public import Nyll.SchemeTheory.Morphisms.RegularPointedFamily

/-! # Descent of covering data through the smooth model after Frobenius -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Fintype k] {S X : Scheme.{u}} [IsIntegral S] [IsAffine S]
    [IsIntegral X] [IsAffine X] (t : Spec (.of k) ⟶ Spec (.of (ULift.{u} ℤ))) [IsFinite t]
    (r : S ⟶ Spec (.of k)) [Smooth r] (q : X ⟶ S) [SmoothOfRelativeDimension 1 q]
    {D : SplittingRule X}

/-- It suffices to solve the problem on pointed opens of relative
curves over an étale base, allowing an inseparable base change. -/
theorem IsCoveringDatum.of_geometric_chart (h : IsCoveringDatum (q ≫ r ≫ t) D)
    (hc : ∀ {B Y V : Scheme.{u}} [IsIntegral B] [IsAffine B] [IsIntegral Y] [IsIntegral V]
      (b : B ⟶ S) [Etale b] (g : Y ⟶ B) [IsProper g] [SmoothOfRelativeDimension 1 g]
      [GeometricallyConnected g] (l : V ⟶ Y) [IsOpenImmersion l] [QuasiCompact l]
      (s : B ⟶ V), s ≫ l ≫ g = 𝟙 B →
      ∀ (a : V ⟶ X) [LocallyOfFiniteType a] (n : ℕ),
        EtaleSquare a (l ≫ g) q (b ≫ r.frobeniusPower n) → (D.pull a).Realizable) :
    D.Realizable := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  obtain ⟨R, U, Z, W, f, j, e, v, n, _, _, _, _, _, _, _, _, _, sq, hv⟩ :=
    exists_smooth_open_model r q
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have he : e ≫ q ≫ r = j ≫ f ≫ R.ι ≫ r := by
    rw [← Category.assoc, sq.w, Category.assoc, Category.assoc, Category.assoc,
      r.frobeniusPower_over]
  have : LocallyOfFiniteType (e ≫ q ≫ r) := by rw [he]; infer_instance
  have := locallyOfFiniteType_of_comp e (q ≫ r)
  have H := h.pull (j ≫ f ≫ R.ι ≫ r ≫ t) e
  have H' : (D.pull e).Realizable := by
    obtain ⟨Y, V, B, a, l, g, b, s, _, _, _, _, _, _, _, _, _, _, _, ha, hs⟩ :=
      (isRegular_of_smooth_over_field (R.ι ≫ r)).exists_pointed_open_subfamily f j
    apply H.of_realizable_pull (isRegular_of_smooth_over_field (j ≫ f ≫ R.ι ≫ r)) a
    rw [SplittingRule.pull_comp]
    have se : EtaleSquare a (l ≫ g) (j ≫ f) b :=
      .of_etale (ha.trans (Category.assoc ..).symm)
    apply hc (b ≫ R.ι) g l s hs _ n
    rw [Category.assoc b]
    exact se.paste sq
  apply h.of_realizable_pull (isRegular_of_smooth_over_field (q ≫ r)) U.ι
  have H'' := SplittingRule.Realizable.pull H' v
  rwa [SplittingRule.pull_comp, hv, ← SplittingRule.pull_comp,
    SplittingRule.HasPoints.frobenius h.points] at H''

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
