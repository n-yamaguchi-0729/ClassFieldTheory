/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGeometricChart
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedRadicalFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.BoundaryRoots

/-! # Bounded data with tame inertia after splitting the boundary -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X S A : Scheme.{u}}
    [IsIntegral X] [IsIntegral S] [IsAffine S] [IsIntegral A]
    (t : Spec (.of k) ⟶ Spec (.of (ULift.{u} ℤ))) [IsFinite t]
    (r : S ⟶ Spec (.of k)) [Smooth r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {D : SplittingRule A} {m n : ℕ} (h : BoundedDatum (j ≫ f ≫ r ≫ t) D m)
    (hu : IsUnit (n : k)) (hi : InertiaFibres D (j ≫ f) m n)
    (ih : ∀ {B : Scheme.{u}} [IsIntegral B] [IsAffine B] (b : B ⟶ S) [Etale b]
      (u : B ⟶ A) [LocallyOfFiniteType u], (∀ x, f (j (u x)) = b x) → (D.pull u).Realizable)

include h hu hi ih in
/-- Kill the vertical inertia by extracting roots along a split boundary.
The induction only uses sections above the indicated base points. -/
theorem BoundedDatum.of_geometric_split (hb : HasSplitBoundary f j) : D.Realizable := by
  let := Fintype.ofFinite k
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have hS := isRegular_of_smooth_over_field r
  have hn : IsUnit (n : Γ(S, ⊤)) := by
    simpa using hu.map ((Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop).hom
  have : NeZero n := ⟨fun he => hu.ne_zero (by rw [he, Nat.cast_zero])⟩
  obtain ⟨E, i, _, _, _, hroot⟩ := exists_boundary_roots_of_regular f j hS hb hn
  let q := i ≫ j ≫ f
  have : SmoothOfRelativeDimension 1 q := by
    unfold q
    rw [← Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (i ≫ j) f
  apply h.toIsCoveringDatum.of_realizable_pull (isRegular_of_smooth_over_field (j ≫ f ≫ r)) i
  apply (h.pull (q ≫ r ≫ t) i).toIsCoveringDatum.of_geometric_chart t r q
  intro B Y V _ _ _ _ b _ g _ _ _ l _ _ u hs' a _ d sq
  have : LocallyOfFiniteType (u ≫ l ≫ g) := by rw [hs']; infer_instance
  have := locallyOfFiniteType_of_comp u (l ≫ g)
  have se : EtaleSquare i q (j ≫ f) (𝟙 S) := .of_etale (Category.comp_id _).symm
  have se' := sq.paste se
  rw [Category.comp_id] at se'
  have hr : BoundaryRoots f j ((a ≫ i) ≫ j) n := by
    rw [Category.assoc]
    exact hroot.precomp a
  rw [SplittingRule.pull_comp]
  apply (h.pull (l ≫ g ≫ b ≫ r ≫ t) (a ≫ i)).toIsCoveringDatum.of_bounded_unramified_family (n := m)
    (b ≫ r ≫ t) g l u hs' (isRegular_of_smooth_over_field (b ≫ r))
    (InertiaFibres.fibre_of_roots (r ≫ t) f j hn hi _ g l (a ≫ i) se' hr)
  rw [SplittingRule.pull_comp]
  apply ih b
  intro x
  have hw := congrArg (fun z => z (u x)) se'.w
  change f (j (i (a (u x)))) = r.frobeniusPower d (b (g (l (u x)))) at hw
  rw [r.frobeniusPower_apply, show g (l (u x)) = x from congrArg (fun z => z x) hs'] at hw
  exact hw

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
