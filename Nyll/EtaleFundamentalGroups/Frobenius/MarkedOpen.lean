/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.InertTest
public import Nyll.EtaleFundamentalGroups.Frobenius.Smooth
public import Nyll.SchemeTheory.Morphisms.SmoothProjectiveChart
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedOpen
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # A dense open supporting marked smooth curves -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p]

/-- A nonempty open on which all finite sets admit simultaneous lifts to
a smooth integral curve. The choice of open precedes both the marked set
and the modulus. The extra points used over projective space ensure that
the pullback curve remains connected. -/
theorem exists_marked_open (hd : 0 < topologicalKrullDim X) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ X), IsIntegral Y ∧ IsOpenImmersion j ∧
      ∀ {S : Set Y}, S.Finite → ∀ m : ℕ, 0 < m →
        ∃ (n : ℕ) (C : Scheme.{u}) (i : C ⟶ Y), 0 < n ∧ Nat.Coprime n m ∧
          IsIntegral C ∧ IsFinite i ∧ SmoothOfRelativeDimension 1 (i ≫ j ≫ p) ∧
          i.LiftsFiniteFieldPoints S n := by
  obtain ⟨P, r, U, Y, j, f, _, _, hr, hdP, _, _, _, _, he⟩ :=
    exists_finite_etale_over_projective_open p hd
  let z := U.toScheme.genericExtensionMorphism (AlgebraicClosure U.toScheme.functionField)
  obtain ⟨T, t, hT, ht, htest⟩ := exists_inert_test_set f
    (dense_fieldFrobeniusElements_smooth (U.ι ≫ r) z)
  refine ⟨Y, j, inferInstance, inferInstance, ?_⟩
  intro S hS m hm
  obtain ⟨n, B, b, hn, hcop, _, _, hb, hl⟩ :=
    exists_finite_smooth_curve_on_open r hr hdP U.ι ((hS.image f).union hT) (m * t)
      (Nat.mul_pos hm ht)
  obtain ⟨hc, hct⟩ := Nat.coprime_mul_iff_right.mp hcop
  have : ConnectedSpace ↑(Limits.pullback b f) :=
    htest b hct (fun x hx ↦ hl x (hx.trans Set.subset_union_right))
  let i := Limits.pullback.snd b f
  have hs : SmoothOfRelativeDimension 1 (i ≫ j ≫ p) := by
    unfold i
    rw [← he, ← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (Limits.pullback.fst b f) (b ≫ U.ι ≫ r)
  have : Smooth (i ≫ j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  refine ⟨n, _, i, hn, hc, isIntegral_of_smooth_of_preconnectedSpace (i ≫ j ≫ p),
    inferInstance, hs, ?_⟩
  intro E _ _ x hx
  exact hl.pullback_snd f x (hx.trans (fun _ hy ↦ Or.inl (Set.mem_image_of_mem f hy)))

end AlgebraicGeometry.FiniteEtale
