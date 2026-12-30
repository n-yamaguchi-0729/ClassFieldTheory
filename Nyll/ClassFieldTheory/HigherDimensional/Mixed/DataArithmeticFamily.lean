/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataSectionBound
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataRadicalFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ArithmeticChart

/-! # Abelian covering data on pointed arithmetic families -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A} {ℓ : ℕ} (h : AbelianDatum (j ≫ f ≫ r) D)
    (hS : IsRegular S) (hℓ : ℓ.Prime) (hp : D.IsPrimary ℓ) (ht : (D.pull s).Realizable)

include hs h hS hℓ hp ht in
/-- Use roots of boundary parameters only after obtaining one
common exponent. The pulled-back labels are unramified. -/
theorem AbelianDatum.of_arithmetic_family [IsDominant r] [IsAffine S]
    (hb : HasSplitBoundary f j) (hu : IsUnit (ℓ : Γ(S, ⊤)))
    (ih : ∀ {B : Scheme.{u}} [IsIntegral B] [IsAffine B] (b : B ⟶ S) [Etale b]
      (u : B ⟶ A) [LocallyOfFiniteType u], (D.pull u).Realizable) :
    D.Realizable := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨m, hm⟩ := h.bound_of_section r f j s hs hS hℓ hp ht (Or.inl ⟨hb, hu⟩)
  have hn : IsUnit (↑(ℓ ^ m) : Γ(S, ⊤)) := by rw [Nat.cast_pow]; exact hu.pow _
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  obtain ⟨E, i, _, _, _, hi⟩ := exists_boundary_roots_of_regular f j hS hb hn
  have : SmoothOfRelativeDimension 1 (i ≫ j ≫ f) := by
    rw [← Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (i ≫ j) f
  obtain ⟨Z, V, B, a, l, g, b, t, _, _, _, _, _, _, _, _, _, _, _, he, hu'⟩ :=
    exists_arithmetic_pointed_chart r hS (i ≫ j ≫ f)
  have hx : (a ≫ i) ≫ j ≫ f = (l ≫ g) ≫ b := by rw [Category.assoc, he, Category.assoc]
  have : LocallyOfFiniteType (t ≫ l ≫ g) := by rw [hu']; infer_instance
  have := locallyOfFiniteType_of_comp t (l ≫ g)
  have hr : BoundaryRoots f j ((a ≫ i) ≫ j) (ℓ ^ m) := by
    rw [Category.assoc]
    exact hi.precomp a
  refine h.toIsCoveringDatum.of_realizable_pull
    (isRegular_of_smooth (j ≫ f) inferInstance hS) (a ≫ i) ?_
  apply (h.pull (l ≫ g ≫ b ≫ r) (a ≫ i)).toIsCoveringDatum.of_unramified_family
    (b ≫ r) g l t hu' (isRegular_of_smooth b inferInstance hS)
    (SplittingRule.Exponent.pull hm _)
    (h.fibre_of_roots r f j hn hm b g l (a ≫ i) (.of_etale hx) hr)
  rw [SplittingRule.pull_comp]
  exact ih b _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
