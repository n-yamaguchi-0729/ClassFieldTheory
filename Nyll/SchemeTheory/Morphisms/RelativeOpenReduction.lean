/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ProperCurveReduction
public import Nyll.SchemeTheory.Morphisms.OpenSubfamily

/-! # Open curve families over a prescribed smooth affine base -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A Y S W Z : Scheme.{u}}

/-- Choose an étale change of an open family making its fibres
geometrically connected and giving a section inside the open. -/
theorem exists_pointed_open_subfamily [IsIntegral S] [IsIntegral Y] [Nonempty A]
    (r : S ⟶ Spec (.of k)) [Smooth r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] :
    ∃ (D V B : Scheme.{u}) (e : V ⟶ A) (l : V ⟶ D) (g : D ⟶ B) (b : B ⟶ S) (s : B ⟶ V),
      IsIntegral V ∧ IsIntegral D ∧ IsIntegral B ∧ IsAffine B ∧ Etale e ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      GeometricallyConnected g ∧ Etale b ∧ e ≫ j ≫ f = l ≫ g ≫ b ∧ s ≫ l ≫ g = 𝟙 _ := by
  obtain ⟨D, V, T, a, u, h, d, _, _, _, _, _, _, _, _, _, _, _, ha⟩ :=
    exists_geometric_open_subfamily r f j
  have : Smooth h := SmoothOfRelativeDimension.smooth 1 h
  obtain ⟨U, _, C, b, t, _, _, _, _, ht⟩ := exists_finiteEtale_multisection (d ≫ r) (u ≫ h)
  obtain ⟨B, _, hB, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd
    (b ≫ U.ι ≫ d ≫ r) (Classical.arbitrary C)
  have : IsAffine B.toScheme := hB
  let w := B.ι ≫ b ≫ U.ι
  have : Etale w := by unfold w; infer_instance
  obtain ⟨D', V', e, l, g, s, _, _, _, _, _, _, _, _, he, hs, -⟩ :=
    exists_pointed_open_change (d ≫ r) h u w (B.ι ≫ t) (by rw [Category.assoc, ht])
  refine ⟨D', V', B, e ≫ a, l, g, w ≫ d, s, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, hs⟩
  rw [Category.assoc, ha, ← Category.assoc u, ← Category.assoc, he]
  simp only [Category.assoc]

variable [Fintype k] [IsIntegral W] [IsAffine W] [IsIntegral Z] [IsAffine Z]
    (c : Z ⟶ Spec (.of k)) [Smooth c] (p : W ⟶ Z)

/-- Keep the base curve in the factorization. The map on the base is
a power of its arithmetic Frobenius, as is the comparison on the original chart. -/
theorem exists_relative_open_reduction (n : ℕ) [SmoothOfRelativeDimension (n + 1) p] :
    ∃ (E A Y B : Scheme.{u}) (e : E ⟶ W) (v : E ⟶ A) (j : A ⟶ Y) (f : Y ⟶ B)
      (r : B ⟶ Z) (a : A ⟶ W) (m : ℕ),
      IsIntegral E ∧ IsOpenImmersion e ∧ IsIntegral A ∧ IsOpenImmersion j ∧ QuasiCompact j ∧
      IsIntegral Y ∧ IsIntegral B ∧ IsAffine B ∧ IsProper f ∧
      SmoothOfRelativeDimension 1 f ∧ SmoothOfRelativeDimension n r ∧
      a ≫ p = j ≫ f ≫ r ≫ c.frobeniusPower m ∧ v ≫ a = e ≫ (p ≫ c).frobeniusPower m := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
  obtain ⟨D, d, i, _, _, _, _, _, hi, _⟩ :=
    exists_integral_compactification_over (𝟙 Z) (𝟙 Z) p p rfl
  obtain ⟨E, Y, B, e, v, f, r, b, m, _, _, _, _, _, _, _, _, hb, hv⟩ :=
    exists_proper_curve_reduction c d (𝟙 Z) p i (hi.trans (Category.comp_id _).symm) n
  rw [Category.comp_id] at hb
  let t := pullback.lift v (e ≫ (p ≫ c).frobeniusPower m)
    (hv.trans (Category.assoc _ _ _).symm)
  let j := pullback.fst b i
  let a := pullback.snd b i
  have : Nonempty ↥(pullback b i) := Nonempty.map t inferInstance
  refine ⟨E, pullback b i, Y, B, e, t, j, f, r, a, m, inferInstance, inferInstance,
    isIntegral_of_isOpenImmersion j, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    pullback.lift_snd _ _ _⟩
  rw [← hi, ← Category.assoc, ← pullback.condition, Category.assoc, hb]

end AlgebraicGeometry
