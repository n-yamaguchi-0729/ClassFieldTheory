/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGeometricChart
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataSectionBound
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataRadicalFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.BoundaryRoots

/-! # Prime-to-characteristic data after splitting the boundary -/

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
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A} {ℓ : ℕ} (h : AbelianDatum (j ≫ f ≫ r ≫ t) D)
    (hℓ : ℓ.Prime) (hp : D.IsPrimary ℓ) (hu : IsUnit (ℓ : k))
    (ih : ∀ {B : Scheme.{u}} [IsIntegral B] [IsAffine B] (b : B ⟶ S) [Etale b]
      (u : B ⟶ A) [LocallyOfFiniteType u], (D.pull u).Realizable)


include hs h hℓ hp hu ih in
theorem AbelianDatum.of_geometric_split (hb : HasSplitBoundary f j) : D.Realizable := by
  let := Fintype.ofFinite k
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType (s ≫ j ≫ f) := by rw [hs]; infer_instance
  have := locallyOfFiniteType_of_comp s (j ≫ f)
  have hS := isRegular_of_smooth_over_field r
  have hu' : IsUnit (ℓ : Γ(S, ⊤)) := by
    simpa using hu.map ((Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop).hom
  obtain ⟨m, hm⟩ := h.bound_of_section (r ≫ t) f j s hs hS hℓ hp
    (ih (𝟙 _) s) (Or.inl ⟨hb, hu'⟩)
  have hn : IsUnit (↑(ℓ ^ m) : Γ(S, ⊤)) := by rw [Nat.cast_pow]; exact hu'.pow _
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  obtain ⟨E, i, _, _, _, hi⟩ := exists_boundary_roots_of_regular f j hS hb hn
  let q := i ≫ j ≫ f
  have : SmoothOfRelativeDimension 1 q := by
    unfold q
    rw [← Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (i ≫ j) f
  apply h.toIsCoveringDatum.of_realizable_pull (isRegular_of_smooth_over_field (j ≫ f ≫ r)) i
  apply (h.pull (q ≫ r ≫ t) i).toIsCoveringDatum.of_geometric_chart t r q
  intro B Y V _ _ _ _ b _ g _ _ _ l _ _ u hs' a _ n sq
  have : LocallyOfFiniteType (u ≫ l ≫ g) := by rw [hs']; infer_instance
  have := locallyOfFiniteType_of_comp u (l ≫ g)
  have se : EtaleSquare i q (j ≫ f) (𝟙 S) := .of_etale (Category.comp_id _).symm
  have se' := sq.paste se
  rw [Category.comp_id] at se'
  have hr : BoundaryRoots f j ((a ≫ i) ≫ j) (ℓ ^ m) := by
    rw [Category.assoc]
    exact hi.precomp a
  rw [SplittingRule.pull_comp]
  apply (h.pull (l ≫ g ≫ b ≫ r ≫ t) (a ≫ i)).toIsCoveringDatum.of_unramified_family
    (b ≫ r ≫ t) g l u hs' (isRegular_of_smooth_over_field (b ≫ r))
    (SplittingRule.Exponent.pull hm _)
    (h.fibre_of_roots (r ≫ t) f j hn hm _ g l (a ≫ i) se' hr)
  rw [SplittingRule.pull_comp]
  exact ih b _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
