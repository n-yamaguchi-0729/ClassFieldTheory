/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ChartComponent
public import Nyll.SchemeTheory.Morphisms.CompactifyMap
public import Nyll.SchemeTheory.Morphisms.NormalizedChart
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart

/-! # Reduction to a proper smooth curve family with a map to the original target -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [Fintype k] {W X Z : Scheme.{u}} [IsIntegral W] [IsIntegral Z]
    (c : Z ⟶ Spec (.of k)) [Smooth c] (p : X ⟶ Z) [IsProper p]
    (σ : Z ⟶ Z) (g : W ⟶ Z) (h : W ⟶ X) (he : h ≫ p = g ≫ σ)

include he in
/-- Cut an affine chart into relative curves, compactify over the given
proper target, and normalize after Frobenius base change. On the original
open the new map agrees with the old one up to a power of Frobenius.
This allows induction in the relative dimension even over imperfect
function fields. -/
theorem exists_proper_curve_reduction (n : ℕ) [SmoothOfRelativeDimension (n + 1) g] :
    ∃ (A Y B : Scheme.{u}) (e : A ⟶ W) (v : A ⟶ Y) (f : Y ⟶ B) (r : B ⟶ Z)
      (j : Y ⟶ X) (m : ℕ), IsIntegral A ∧ IsOpenImmersion e ∧
      IsIntegral Y ∧ IsIntegral B ∧ IsAffine B ∧ IsProper f ∧
      SmoothOfRelativeDimension 1 f ∧ SmoothOfRelativeDimension n r ∧
      j ≫ p = f ≫ r ≫ c.frobeniusPower m ≫ σ ∧
      v ≫ j = e ≫ (g ≫ c).frobeniusPower m ≫ h := by
  obtain ⟨V, S, e, d, t, _, _, _, _, _, _, _, hd, _⟩ :=
    exists_smooth_curve_chart g n (Classical.arbitrary W)
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : Smooth t := SmoothOfRelativeDimension.smooth n t
  obtain ⟨D, q, a, b, _, _, _, _, ha, hb, hb'⟩ :=
    exists_integral_compactification_over p (t ≫ σ) d (e ≫ h)
      (by rw [Category.assoc, he, ← Category.assoc d t, hd, Category.assoc])
  have : SmoothOfRelativeDimension 1 (a ≫ q) := ha.symm ▸ inferInstance
  obtain ⟨m, U, hu, haU, hsm⟩ := exists_frobenius_normalized_family (t ≫ c) q
    (generic_fiber_dimension_of_smooth_open q a).le
  let F := (t ≫ c).frobeniusPower m
  let z := pullback.snd q F
  let u := pullback.fst q F
  let ν := normalizationOverField k (z ≫ t ≫ c)
  have : IsFinite ν := isFinite_normalizationOverField k (z ≫ t ≫ c)
  obtain ⟨V', i, w, _, hi, hw, hw', -⟩ := exists_normalized_chart (t ≫ c) q a m
  change SmoothOfRelativeDimension 1 (i ≫ ν ≫ z) at hi
  change w ≫ i ≫ ν ≫ z = a ≫ q at hw
  change w ≫ i ≫ ν ≫ u = ((a ≫ q) ≫ t ≫ c).frobeniusPower m ≫ a at hw'
  have : Smooth (w ≫ i ≫ ν ≫ z) := by rw [hw, ha]; infer_instance
  obtain ⟨Y, f, l, A, v, _, _, _, _, hA, hf, hv⟩ :=
    exists_integral_curve_component (t ≫ c) (ν ≫ z) i w U hu haU
  have : Nonempty A.toScheme := hA.to_subtype
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  refine ⟨_, Y, _, A.ι ≫ e, v, f, U.ι ≫ t, l ≫ ν ≫ u ≫ b, m,
    isIntegral_of_isOpenImmersion A.ι, inferInstance, inferInstance,
    isIntegral_of_isOpenImmersion U.ι, haU, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n U.ι t
  · have hF : F ≫ t = t ≫ c.frobeniusPower m :=
      Scheme.Hom.frobeniusPower_naturality (t ≫ c) c t m
    have hz : u ≫ q = z ≫ F := pullback.condition
    simp only [Category.assoc, hb']
    rw [← Category.assoc u q, hz, Category.assoc z F, ← Category.assoc F t, hF,
      ← Category.assoc f U.ι, hf]
    simp only [Category.assoc]
  · rw [← Category.assoc v, hv]
    have hF := Scheme.Hom.frobeniusPower_naturality ((a ≫ q) ≫ t ≫ c) (g ≫ c) e m
    simp only [Category.assoc]
    rw [← Category.assoc ν u b,
      ← Category.assoc i (ν ≫ u) b, ← Category.assoc w (i ≫ ν ≫ u) b, hw']
    simp only [Category.assoc, hb]
    rw [Category.assoc a] at hF
    rw [← Category.assoc _ e, hF, Category.assoc]

end AlgebraicGeometry
