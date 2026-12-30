/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RootedCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ArithmeticChart

/-! # Killing bounded characters of a split arithmetic family -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A Y B V : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) (hpow : ∀ a, n • θ a = 0)
    [IsIntegral B] (b : B ⟶ S) [Etale b]
    (g : Y ⟶ B) [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
    (l : V ⟶ Y) [IsOpenImmersion l] [QuasiCompact l]
    (e : V ⟶ A) [Etale e] (he : e ≫ j ≫ f = l ≫ g ≫ b)
    (hr : BoundaryRoots f j (e ≫ j) n) (s : B ⟶ V) (hs : s ≫ l ≫ g = 𝟙 B)

include ht hθ hn hpow he hr hs in
/-- The new section after extraction of roots can have a nontrivial
character. Apply reciprocity on the new base before using the uniform cover. -/
theorem etaleTrivial_of_rooted_chart [IsIntegral S] [IsAffine B] [IsDominant r] [NeZero n]
    (hS : IsRegular S) (ih : EtaleReciprocity r) :
    EtaleTrivial (j ≫ f ≫ r) θ := by
  have : IsDominant b := ⟨b.isOpenMap.isOpen_range.dense (Set.range_nonempty b)⟩
  have hB := isRegular_of_smooth b inferInstance hS
  have := isNormal_of_isRegular B hB
  have : LocallyOfFiniteType (s ≫ l ≫ g) := by rw [hs]; infer_instance
  have := locallyOfFiniteType_of_comp s (l ≫ g)
  let z := B.algClosedPointHom (Classical.arbitrary B)
  obtain ⟨D, a, _, _, _, -, ha⟩ := ArithmeticSequence.exists_trivial_base
    (b ≫ r) (j ≫ f ≫ r) θ (ih b z) (s ≫ e) hθ (NeZero.ne n)
  let d := pullback.snd g a
  let i := pullback.fst g a
  let m := pullback.snd l i
  let u := pullback.fst l i
  obtain ⟨_, _, t, ht₁, ht₂⟩ := exists_integral_pointed_lift g l
    (IsPullback.of_hasPullback g a) (a ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
  have hx : (u ≫ e) ≫ j ≫ f = m ≫ d ≫ a ≫ b := by
    unfold u m d i
    rw [Category.assoc, he, ← Category.assoc, pullback.condition, Category.assoc,
      ← Category.assoc (pullback.fst g a), pullback.condition, Category.assoc]
  have hr' : BoundaryRoots f j ((u ≫ e) ≫ j) n := by
    rw [Category.assoc]
    exact hr.precomp u
  refine etaleTrivial_of_rooted_section r f j ht θ hθ hn hpow (a ≫ b) d m (u ≫ e) hx hr'
    t ht₁ (isRegular_of_smooth a inferInstance hB) ?_
  intro F _ _ w
  have htu : t ≫ u = a ≫ s := ht₂
  rw [← Category.assoc t, htu, Category.assoc]
  exact ha w

include ht hθ hn hpow in
/-- A finite exponent invertible on the base suffices for triviality
after an étale change of the open family. -/
theorem etaleTrivial_of_split_exponent [IsIntegral S] [IsIntegral X] [Nonempty A]
    [IsAffine S] [IsDominant r] (hS : IsRegular S) (ih : EtaleReciprocity r)
    (hb : HasSplitBoundary f j) : EtaleTrivial (j ≫ f ≫ r) θ := by
  have : NeZero n := ⟨fun h => hn.ne_zero (by rw [h, Nat.cast_zero])⟩
  obtain ⟨E, i, _, _, _, hi⟩ := exists_boundary_roots_of_regular f j hS hb hn
  have : SmoothOfRelativeDimension 1 (i ≫ j ≫ f) := by
    rw [← Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (i ≫ j) f
  obtain ⟨D, U, C, a, l, g, b, s, _, _, _, _, _, _, _, _, _, _, _, he, hs⟩ :=
    exists_arithmetic_pointed_chart r hS (i ≫ j ≫ f)
  exact etaleTrivial_of_rooted_chart r f j ht θ hθ hn hpow b g l (a ≫ i)
    ((Category.assoc ..).trans he) (by rw [Category.assoc]; exact hi.precomp a) s hs hS ih

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
