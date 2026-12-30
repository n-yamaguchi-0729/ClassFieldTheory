/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedArithmeticFamily
public import Nyll.SchemeTheory.Morphisms.IntegerRegular
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart
public import Nyll.SchemeTheory.Morphisms.ArithmeticInversion

/-! # Bounded covering data on regular arithmetic schemes -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

private def ArithmeticBoundedCase (m n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [SmoothOfRelativeDimension n p] [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    (D : SplittingRule X), BoundedDatum p D m → IsUnit (m.factorial : Γ(X, ⊤)) →
      D.Realizable

private theorem arithmeticBoundedCase_induction (m n : ℕ) :
    ArithmeticBoundedCase.{u} m n := by
  induction n with
  | zero =>
    intro X _ p _ _ _ _ D h _
    have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
    have := isNormal_of_isRegular _ (isRegular_of_smooth p inferInstance isRegular_spec_uliftInt)
    have := p.arithmetic_dominant
    obtain ⟨K, _, _, j, _⟩ :=
      p.exists_horizontal_open p.arithmetic_dimension_le_one p.arithmetic_generic_nonclosed
    intro E _ _ z
    simpa only [SplittingRule.pull_id] using
      h.toIsCoveringDatum.test (.horizontal K j) (𝟙 X) z
  | succ n ih =>
    intro X _ p _ _ _ _ P h hu
    have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
    have := p.arithmetic_dominant
    have hX := isRegular_of_smooth p inferInstance isRegular_spec_uliftInt
    obtain ⟨U, S, a, q, r, _, _, _, _, _, _, _, -, -⟩ :=
      exists_smooth_curve_chart p n (genericPoint X)
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have := r.arithmetic_dominant
    have hS := isRegular_of_smooth r inferInstance isRegular_spec_uliftInt
    obtain ⟨D, V, B, e, l, g, b, s, _, _, _, _, _, _, _, _, _, _, _, -, -, hb⟩ :=
      exists_arithmetic_split_chart r hS q
    have hB := isRegular_of_smooth b inferInstance hS
    have : IsDominant b := ⟨b.isOpenMap.isOpen_range.dense (Set.range_nonempty b)⟩
    have hunit {Y : Scheme.{u}} (i : Y ⟶ X) : IsUnit (m.factorial : Γ(Y, ⊤)) := by
      simpa only [map_natCast] using hu.map i.appTop.hom
    have lower {Y : Scheme.{u}} [IsAffine Y] [IsIntegral Y] (t : Y ⟶ S) [Etale t]
        (u : Y ⟶ X) [LocallyOfFiniteType u] : (P.pull u).Realizable := by
      have : SmoothOfRelativeDimension n (t ≫ r) := by
        simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n t r
      exact ih (t ≫ r) _ (h.pull _ u) (hunit u)
    apply h.toIsCoveringDatum.of_realizable_pull hX (e ≫ a)
    apply (h.pull (l ≫ g ≫ b ≫ r) (e ≫ a)).of_arithmetic_family (b ≫ r) g l hB
      hb (hunit (s ≫ e ≫ a))
    intro Y _ _ t _ u _
    rw [SplittingRule.pull_comp]
    exact lower (t ≫ b) _

/-- A bounded covering datum, with no commutativity hypothesis, is effective
on a regular integral scheme dominant over the integers. -/
theorem BoundedDatum.realizable_of_dominant {X : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p] [IsSeparated p]
    [QuasiCompact p] [IsDominant p] {D : SplittingRule X}
    {m : ℕ} (h : BoundedDatum p D m) (hX : IsRegular X) : D.Realizable := by
  obtain ⟨V, hv, -, hu⟩ := p.exists_affine_inverting (Nat.factorial_ne_zero m)
  have : Nonempty V.toScheme := ⟨⟨_, hv⟩⟩
  have := isIntegral_of_isOpenImmersion V.ι
  have : IsDominant V.ι := V.ι.isDominant_of_isOpenImmersion
  obtain ⟨U, hx, hs, _⟩ := (V.ι ≫ p).exists_smooth_arithmetic_open
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hs
  have := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (U.ι ≫ V.ι ≫ p)
  apply h.toIsCoveringDatum.of_realizable_pull hX (U.ι ≫ V.ι)
  exact arithmeticBoundedCase_induction m n (U.ι ≫ V.ι ≫ p) _ (h.pull _ _)
    (by simpa only [map_natCast] using hu.map U.ι.appTop.hom)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
