/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCriterion
import Nyll.SchemeTheory.Morphisms.PointedSubfamily
import Nyll.SchemeTheory.Morphisms.ProperCurveReduction

/-! # Induction on the relative dimension of a test over a curve -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Z D W : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsIntegral W]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X) (c : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    [IsSeparated c] [QuasiCompact c] (f : D ⟶ Z) [IsProper f] (j : D ⟶ X) [Etale j]
    (hj : f ≫ c = j ≫ p)

include hj in
/-- Relative dimension induction for test maps. Properness is required
only for the ambient family over the curve. In a section step the map
from the new test need not be étale. The endomorphism of the base records
the purely inseparable changes made in normalizing the generic fibres. -/
theorem proper_test (n : ℕ) (g : W ⟶ Z) [SmoothOfRelativeDimension n g]
    [IsSeparated g] [QuasiCompact g] (σ : Z ⟶ Z) (ho : σ ≫ c = c)
    (hs : ∀ x, σ x = x) (a : W ⟶ D) (ha : a ≫ f = g ≫ σ) :
    TestCriterion p z (a ≫ j) := by
  let := Fintype.ofFinite k
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  induction n generalizing W σ with
  | zero =>
    have : Etale g := (Etale.iff_smoothOfRelativeDimension_zero g).mpr inferInstance
    have : SmoothOfRelativeDimension 1 (g ≫ c) := smoothOfRelativeDimension_comp 0 1 g c
    have : LocallyOfFiniteType (σ ≫ c) := by rw [ho]; infer_instance
    have := LocallyOfFiniteType.of_comp this
    have : LocallyQuasiFinite σ := LocallyQuasiFinite.of_injective
      (fun x y h => by rwa [hs, hs] at h)
    have : LocallyQuasiFinite (a ≫ f) := by rw [ha]; infer_instance
    have := LocallyQuasiFinite.of_comp a f
    apply testCriterion_curve p z (a ≫ j) (g ≫ c)
    rw [Category.assoc, ← hj, ← Category.assoc, ha, Category.assoc, ho]
  | succ n ih =>
    have : Smooth g := SmoothOfRelativeDimension.smooth (n + 1) g
    obtain ⟨A, Y, B, e, v, l, r, t, m, _, _, _, _, _, _, _, _, ht, hv⟩ :=
      exists_proper_curve_reduction c f σ g a ha n
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have : Smooth l := SmoothOfRelativeDimension.smooth 1 l
    obtain ⟨C, S, i, b, u, s, _, _, _, _, _, _, _, _, _, hs', he⟩ :=
      exists_pointed_subfamily (r ≫ c) l
    have hσ : (c.frobeniusPower m ≫ σ) ≫ c = c := by
      rw [Category.assoc, ho, c.frobeniusPower_over]
    have hσ' : ∀ x, (c.frobeniusPower m ≫ σ) x = x := by
      intro x
      rw [Scheme.Hom.comp_apply, hs, c.frobeniusPower_apply]
    have htc : (t ≫ j) ≫ p = l ≫ r ≫ c := by
      rw [Category.assoc, ← hj, ← Category.assoc, ht, Category.assoc, Category.assoc, hσ]
    have hsec : (s ≫ i ≫ t) ≫ f = (b ≫ r) ≫ c.frobeniusPower m ≫ σ := by
      rw [Category.assoc, Category.assoc, ht, ← Category.assoc i, he, Category.assoc,
        ← Category.assoc s, hs', Category.id_comp, Category.assoc]
    have : SmoothOfRelativeDimension n (b ≫ r) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
    have := LocallyOfFiniteType.isLocallyNoetherian c
    have := QuasiCompact.compactSpace_of_compactSpace c
    have : IsNoetherian Z := ⟨⟩
    have h := ih (b ≫ r) (c.frobeniusPower m ≫ σ) hσ hσ' _ hsec
    rw [Category.assoc, Category.assoc] at h
    have hC : TestCriterion p z (i ≫ t ≫ j) := by
      apply TestCriterion.of_section (b ≫ r ≫ c) u s hs' _ h
      rw [Category.assoc, htc, ← Category.assoc, he, Category.assoc]
    have hY := TestCriterion.of_etale (l ≫ r ≫ c) htc i hC
    have hA := hY.comp v
    rw [← Category.assoc, hv, Category.assoc, Category.assoc] at hA
    have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ c)
    apply TestCriterion.of_frobeniusPower (g ≫ c) (n := m)
    apply TestCriterion.of_etale (g ≫ c) _ e hA
    rw [Category.assoc, Category.assoc, ← hj, ← Category.assoc a, ha, Category.assoc g, ho,
      Scheme.Hom.frobeniusPower_over]

end HigherDimensionalClassFieldTheory.Wiesend
