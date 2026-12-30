/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFamilyTest
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalPrimary

/-! # Reapplying induction on the base after a change of curve family -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X S A Y : Scheme.{u}}
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] {d : ℕ}

/-- The induction hypothesis is inherited along every test morphism.
No control over the dimension of the target is needed. -/
theorem AffineTests.map (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] (θ : Classes p →+ T)
    (h : AffineTests p θ d) (q : Y ⟶ Spec (.of k)) [Smooth q] [IsSeparated q]
    (a : Y ⟶ X) [LocallyOfFiniteType a] (ha : a ≫ p = q) :
    AffineTests q (θ.comp (mapClasses q p a ha)) d := by
  intro B _ _ r _ b hb
  apply (interpolates_mapClasses_iff p θ q a ha b).mpr
  apply h r (b ≫ a)
  rw [Category.assoc, ha, hb]

variable [DiscreteTopology T] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)

include ht hθ in
/-- Choose a new multisection in the altered open. Its values can be
killed by induction, so no lift of an old section is required. -/
theorem etaleTrivial_of_unramified_fibres [SmoothOfRelativeDimension d r]
    (ih : AffineTests (j ≫ f ≫ r) θ d) (hu : VerticalUnits (j ≫ f ≫ r) θ (j ≫ f))
    (n : ℕ) [NeZero n] (hn : ∀ a, n • θ a = 0) : EtaleTrivial (j ≫ f ≫ r) θ := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨B, b, s, _, _, _, hs, hσ⟩ :=
    ih.exists_killed_multisection (j ≫ f ≫ r) θ r f j (𝟙 _) (Category.id_comp _)
  obtain ⟨t, ψ, ht', hc, hr, hv, hk, he⟩ :=
    exists_open_section_restriction r f j θ hθ b s hs
      (by intro F _ _ w; simpa only [Category.comp_id] using hσ w)
  apply he
  apply etaleTrivial_of_bounded_vertical (b ≫ r) (pullback.fst b f)
    (pullback.snd j (pullback.snd b f)) t ht' ht ψ hc (hk hu) hv n
  intro a
  obtain ⟨c, ha⟩ := hr a
  rw [ha, hn]

end HigherDimensionalClassFieldTheory.Wiesend
