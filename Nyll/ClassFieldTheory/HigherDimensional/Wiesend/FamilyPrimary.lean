/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyExponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyTrivialization
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Étale triviality over a base on which the section has trivial character -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (f ≫ r) →+ T) (hθ : Continuous θ)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (f ≫ r) (w ≫ s)) = 0)

include hs ht hθ hσ in
/-- Shrink the base to spread a cover controlling all geometric
characters of the given exponent, and then kill the arithmetic values. -/
theorem etaleTrivial_of_bounded_on_family (n : ℕ) [NeZero n] (hn : ∀ a, n • θ a = 0) :
    EtaleTrivial (f ≫ r) θ := by
  obtain ⟨U, _, ha, _, V, hV, h⟩ := exists_uniform_trivializer_of_proper_smooth_curve f n
  have : IsAffine U.toScheme := ha
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_smooth_of_preconnectedSpace (Limits.pullback.fst U.ι f ≫ U.ι ≫ r)
  obtain ⟨t, ψ, ht', hc, hr, hv, he⟩ :=
    exists_section_restriction r f θ hθ U.ι (U.ι ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
      (by intro F _ _ w; rw [← Category.assoc]; exact hσ (w ≫ U.ι))
  have hn' : ∀ a, n • ψ a = 0 := by
    intro a
    obtain ⟨c, he⟩ := hr a
    rw [he]
    exact hn c
  have hh := etaleTrivial_of_uniform_cover (U.ι ≫ r)
    (Limits.pullback.fst U.ι f) t ht' ht ψ hc hv n hn' V h
  exact he hh

include hs ht hθ hσ in
/-- No boundedness assumption is required on a primary character.
The two restrictions of the base need not be the same. -/
theorem etaleTrivial_of_primary_on_family {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) : EtaleTrivial (f ≫ r) θ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨U, _, ha, _, _, d, h⟩ := Curves.exists_curve_family_frobenius_bound.{u, v} r f ℓ
  have : IsAffine U.toScheme := ha
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let Y := Limits.pullback U.ι f
  have : IsIntegral Y :=
    isIntegral_of_smooth_of_preconnectedSpace (Limits.pullback.fst U.ι f ≫ U.ι ≫ r)
  obtain ⟨t, ψ, ht', hc, hr, hv, he⟩ :=
    exists_section_restriction r f θ hθ U.ι (U.ι ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
      (by intro F _ _ w; rw [← Category.assoc]; exact hσ (w ≫ U.ι))
  have hp' (a) : ∃ m : ℕ, ℓ ^ m • ψ a = 0 := by
    obtain ⟨c, he⟩ := hr a
    rw [he]
    exact hp c
  let z := Y.algClosedPointHom (Classical.arbitrary Y)
  have hb := h t ht' (z ≫ Limits.pullback.fst U.ι f)
  obtain ⟨n, hn, he'⟩ := exists_family_exponent (U.ι ≫ r)
    (Limits.pullback.fst U.ι f) t ht' ht ψ hc hv hℓ hp' z hb
  have : NeZero n := ⟨hn.ne'⟩
  have hh := etaleTrivial_of_bounded_on_family (U.ι ≫ r)
    (Limits.pullback.fst U.ι f) t ht' ht ψ hc hv n he'
  exact he hh

end HigherDimensionalClassFieldTheory.Wiesend
