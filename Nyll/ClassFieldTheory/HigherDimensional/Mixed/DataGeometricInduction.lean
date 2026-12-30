/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGeometricFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataVerticalUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataLowDimension
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart

/-! # Primary effectivity over finite fields

The induction applies either over a point with an invertible prime, or
over a smooth curve with unramified labels in its fibres. -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {Z : Scheme.{u}} [IsIntegral Z]
    (t : Spec (.of k) ⟶ Spec (.of (ULift.{u} ℤ))) [IsFinite t]
    (c : Z ⟶ Spec (.of k)) [Smooth c] [IsSeparated c] [QuasiCompact c]
    (hc : Etale c ∨ SmoothOfRelativeDimension 1 c)
    {ℓ : ℕ} (hℓ : ℓ.Prime)

private def GeometricDataCase (ℓ n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Z) [SmoothOfRelativeDimension n p]
    [QuasiCompact p] [IsSeparated p] (D : SplittingRule X),
      AbelianDatum (p ≫ c ≫ t) D → D.IsPrimary ℓ →
        (IsUnit (ℓ : k) ∨ UnramifiedFibres D p) → D.Realizable

include hc hℓ in
private theorem geometricDataCase_induction (n : ℕ) : GeometricDataCase t c ℓ n := by
  let := Fintype.ofFinite k
  induction n with
  | zero =>
    intro X _ p _ _ _ D h _ _
    have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
    rcases hc with hc | hc
    · exact h.toIsCoveringDatum.of_etale_field (p ≫ c)
    · have : SmoothOfRelativeDimension 1 (p ≫ c) := smoothOfRelativeDimension_comp 0 1 p c
      have := isNormal_of_isRegular X (isRegular_of_smooth_over_field (p ≫ c))
      apply h.toIsCoveringDatum.of_dimension_one
      simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension (p ≫ c) 1
  | succ n ih =>
    intro X _ p _ _ _ D h hp hu
    have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
    obtain ⟨U, S, a, q, r, _, _, _, _, _, _, _, ha, -⟩ :=
      exists_smooth_curve_chart p n (genericPoint X)
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have : QuasiCompact r := QuasiCompact.of_comp r c
    have : IsSeparated r := IsSeparated.of_comp r c
    apply h.toIsCoveringDatum.of_realizable_pull (isRegular_of_smooth_over_field (p ≫ c)) a
    apply (h.pull (q ≫ (r ≫ c) ≫ t) a).toIsCoveringDatum.of_geometric_chart t (r ≫ c) q
    intro B Y V _ _ _ _ b _ f _ _ _ j _ _ s hs e _ m sq
    rw [SplittingRule.pull_comp]
    have H := h.pull (j ≫ f ≫ b ≫ r ≫ c ≫ t) (e ≫ a)
    have H' : AbelianDatum (j ≫ f ≫ (b ≫ r ≫ c) ≫ t) (D.pull (e ≫ a)) :=
      h.pull _ _
    have hp' : (D.pull (e ≫ a)).IsPrimary ℓ := SplittingRule.IsPrimary.pull hp (e ≫ a)
    have : SmoothOfRelativeDimension n (b ≫ r) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
    rcases hu with hu | hu
    · apply H'.of_geometric_family t (b ≫ r ≫ c) f j s hs hℓ hp' hu
      intro T _ _ d _ u _
      have : SmoothOfRelativeDimension n (d ≫ b ≫ r) := by
        simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n d (b ≫ r)
      rw [SplittingRule.pull_comp]
      exact ih (d ≫ b ≫ r) _ (h.pull _ _) (SplittingRule.IsPrimary.pull hp _) (.inl hu)
    · have he : (e ≫ a) ≫ p = (j ≫ f) ≫ (b ≫ r) ≫ c.frobeniusPower m := by
        rw [Category.assoc, ← ha, ← Category.assoc, sq.w, Category.assoc (j ≫ f),
          Category.assoc b, (r ≫ c).frobeniusPower_naturality c r, Category.assoc b]
      apply H.of_primary_unramified (b ≫ r ≫ c ≫ t) f j s hs
        (isRegular_of_smooth_over_field (b ≫ r ≫ c)) hℓ hp' _
        (hu.pull _ _ _ he)
      have : LocallyOfFiniteType (s ≫ j ≫ f) := by rw [hs]; infer_instance
      have := locallyOfFiniteType_of_comp s (j ≫ f)
      rw [SplittingRule.pull_comp]
      apply ih (b ≫ r) _ (h.pull _ _) (SplittingRule.IsPrimary.pull hp _)
      right
      apply hu.pull _ _ (c.frobeniusPower m)
      rw [Category.assoc, he, ← Category.assoc, hs, Category.id_comp]

include hc hℓ in
theorem AbelianDatum.realizable_over_smooth_base {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Z) [Smooth p] [QuasiCompact p] [IsSeparated p]
    {D : SplittingRule X} (h : AbelianDatum (p ≫ c ≫ t) D) (hp : D.IsPrimary ℓ)
    (hu : IsUnit (ℓ : k) ∨ UnramifiedFibres D p) : D.Realizable := by
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  exact geometricDataCase_induction t c hc hℓ n p D h hp hu

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
