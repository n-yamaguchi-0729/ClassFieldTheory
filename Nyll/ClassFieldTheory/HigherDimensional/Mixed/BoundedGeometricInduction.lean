/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedGeometricFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataLowDimension
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart

/-! # Effectivity over finite fields with a uniform invertible inertia exponent -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {Z : Scheme.{u}} [IsIntegral Z]
    (t : Spec (.of k) ⟶ Spec (.of (ULift.{u} ℤ))) [IsFinite t]
    (c : Z ⟶ Spec (.of k)) [Smooth c] [IsSeparated c] [QuasiCompact c]
    (hc : Etale c ∨ SmoothOfRelativeDimension 1 c)
    {B e : ℕ} (hu : IsUnit (e : k))

private def BoundedGeometricCase (B e n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Z) [SmoothOfRelativeDimension n p]
    [QuasiCompact p] [IsSeparated p] (D : SplittingRule X),
      BoundedDatum (p ≫ c ≫ t) D B → InertiaFibres D p B e → D.Realizable

include hc hu in
private theorem boundedGeometricCase_induction (n : ℕ) : BoundedGeometricCase t c B e n := by
  let := Fintype.ofFinite k
  induction n with
  | zero =>
    intro X _ p _ _ _ D h _
    have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
    rcases hc with hc | hc
    · exact h.toIsCoveringDatum.of_etale_field (p ≫ c)
    · have : SmoothOfRelativeDimension 1 (p ≫ c) := smoothOfRelativeDimension_comp 0 1 p c
      have := isNormal_of_isRegular X (isRegular_of_smooth_over_field (p ≫ c))
      apply h.toIsCoveringDatum.of_dimension_one
      simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension (p ≫ c) 1
  | succ n ih =>
    intro X _ p _ _ _ D h hi
    have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
    obtain ⟨U, S, a, q, r, _, _, _, _, _, _, _, ha, -⟩ :=
      exists_smooth_curve_chart p n (genericPoint X)
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have : QuasiCompact r := QuasiCompact.of_comp r c
    have : IsSeparated r := IsSeparated.of_comp r c
    apply h.toIsCoveringDatum.of_realizable_pull (isRegular_of_smooth_over_field (p ≫ c)) a
    apply (h.pull (q ≫ (r ≫ c) ≫ t) a).toIsCoveringDatum.of_geometric_chart t (r ≫ c) q
    intro S' Y V _ _ _ _ b _ f _ _ _ j _ _ s hs v _ m sq
    rw [SplittingRule.pull_comp]
    have H : BoundedDatum (j ≫ f ≫ (b ≫ r ≫ c) ≫ t) (D.pull (v ≫ a)) B :=
      h.pull _ _
    have : SmoothOfRelativeDimension n (b ≫ r) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
    have he : (v ≫ a) ≫ p = (j ≫ f) ≫ (b ≫ r) ≫ c.frobeniusPower m := by
      rw [Category.assoc, ← ha, ← Category.assoc, sq.w, Category.assoc (j ≫ f),
        Category.assoc b, (r ≫ c).frobeniusPower_naturality c r, Category.assoc b]
    have hm (x) : p (a (v x)) = r (b (f (j x))) := by
      have hx := congrArg (fun z => z x) he
      change p (a (v x)) = c.frobeniusPower m (r (b (f (j x)))) at hx
      rwa [c.frobeniusPower_apply] at hx
    apply H.of_geometric_family t (b ≫ r ≫ c) f j s hs hu
      (hi.pull (v ≫ a) (j ≫ f) (b ≫ r) hm)
    intro T _ _ d _ u _ hcomp
    have : SmoothOfRelativeDimension n (d ≫ b ≫ r) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n d (b ≫ r)
    rw [SplittingRule.pull_comp]
    refine ih (d ≫ b ≫ r) _ (h.pull _ _) (hi.pull _ _ (𝟙 _) ?_)
    exact fun x => (hm (u x)).trans (congrArg (r ∘ b) (hcomp x))

include hc hu in
/-- Induction in the relative dimension, keeping both the order and
the invertible inertia exponent fixed at each step. -/
theorem BoundedDatum.realizable_over_smooth_base {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Z) [Smooth p] [QuasiCompact p] [IsSeparated p]
    {D : SplittingRule X} (h : BoundedDatum (p ≫ c ≫ t) D B)
    (hi : InertiaFibres D p B e) : D.Realizable := by
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  exact boundedGeometricCase_induction t c hc hu n p D h hi

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
