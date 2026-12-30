/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedRadicalFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ArithmeticChart

/-! # Realizing bounded covering data over an arithmetic curve fibration -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {D : SplittingRule A} {n : ℕ} (h : BoundedDatum (j ≫ f ≫ r) D n)
    (hS : IsRegular S)

include h hS in
/-- After inverting the factorial of the order bound, a split boundary
can be handled uniformly by extraction of roots. -/
theorem BoundedDatum.of_arithmetic_family [IsDominant r] [IsAffine S]
    (hb : HasSplitBoundary f j) (hu : IsUnit (n.factorial : Γ(S, ⊤)))
    (ih : ∀ {B : Scheme.{u}} [IsIntegral B] [IsAffine B] (b : B ⟶ S) [Etale b]
      (u : B ⟶ A) [LocallyOfFiniteType u], (D.pull u).Realizable) :
    D.Realizable := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  obtain ⟨E, i, _, _, _, hi⟩ := exists_boundary_roots_of_regular f j hS hb hu
  have : SmoothOfRelativeDimension 1 (i ≫ j ≫ f) := by
    rw [← Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (i ≫ j) f
  obtain ⟨Z, V, B, a, l, g, b, t, _, _, _, _, _, _, _, _, _, _, _, he, hu'⟩ :=
    exists_arithmetic_pointed_chart r hS (i ≫ j ≫ f)
  have hx : (a ≫ i) ≫ j ≫ f = (l ≫ g) ≫ b := by rw [Category.assoc, he, Category.assoc]
  have : LocallyOfFiniteType (t ≫ l ≫ g) := by rw [hu']; infer_instance
  have := locallyOfFiniteType_of_comp t (l ≫ g)
  have hr : BoundaryRoots f j ((a ≫ i) ≫ j) n.factorial := by
    rw [Category.assoc]
    exact hi.precomp a
  refine h.toIsCoveringDatum.of_realizable_pull
    (isRegular_of_smooth (j ≫ f) inferInstance hS) (a ≫ i) ?_
  apply (h.pull (l ≫ g ≫ b ≫ r) (a ≫ i)).toIsCoveringDatum.of_bounded_unramified_family (n := n)
    (b ≫ r) g l t hu' (isRegular_of_smooth b inferInstance hS)
    (InertiaFibres.fibre_of_roots r f j hu (h.inertiaFibres_factorial _)
      b g l (a ≫ i) (.of_etale hx) hr)
  rw [SplittingRule.pull_comp]
  exact ih b _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
