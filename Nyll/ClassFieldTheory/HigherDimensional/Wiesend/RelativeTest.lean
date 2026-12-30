/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeCriterion
public import Nyll.SchemeTheory.Morphisms.RelativeOpenReduction

/-! # Relative dimension induction for the vertical quotient -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Z R W : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsAffine Z]
    [IsIntegral W] [IsAffine W] (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p]
    [QuasiCompact p] (z : Spec (.of Ω) ⟶ X) (g : X ⟶ R)
    {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (F : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* B) (hF : VerticalTarget p z g F)
    (c : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

include hF in
/-- Induction on the dimension over the fixed affine base curve. The
quasi-finite map from that base to the original base may be inseparable.
In particular the induction allows arbitrarily many Frobenius changes. -/
theorem relative_test (n : ℕ) (q : W ⟶ Z) [SmoothOfRelativeDimension n q]
    (σ : Z ⟶ R) [LocallyQuasiFinite σ] (a : W ⟶ X) (ha : a ≫ p = q ≫ c)
    (hg : a ≫ g = q ≫ σ) : RelativeCriterion p z g F a := by
  let := Fintype.ofFinite k
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  induction n generalizing W σ with
  | zero =>
    have : Etale q := (Etale.iff_smoothOfRelativeDimension_zero q).mpr inferInstance
    have : SmoothOfRelativeDimension 1 (q ≫ c) := smoothOfRelativeDimension_comp 0 1 q c
    exact RelativeCriterion.of_curve (q ≫ c) ha (by rw [hg]; infer_instance)
  | succ n ih =>
    have : Smooth q := SmoothOfRelativeDimension.smooth (n + 1) q
    obtain ⟨E, A, Y, S, e, v, j, f, r, t, m, _, _, _, _, _, _, _, _, _, _, _, ht, hv⟩ :=
      exists_relative_open_reduction c q n
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    obtain ⟨D, V, U, u, l, d, b, s, _, _, _, _, _, _, _, _, _, _, _, hu, hs⟩ :=
      exists_pointed_open_subfamily (r ≫ c) f j
    have hta : (t ≫ a) ≫ p = j ≫ f ≫ r ≫ c := by
      rw [Category.assoc, ha, ← Category.assoc t q, ht]
      simp only [Category.assoc, Scheme.Hom.frobeniusPower_over]
    have hx : (u ≫ t ≫ a) ≫ p = l ≫ d ≫ b ≫ r ≫ c := by
      rw [Category.assoc, hta, ← Category.assoc j, ← Category.assoc, hu]
      simp only [Category.assoc]
    have hy : (u ≫ t ≫ a) ≫ g = (l ≫ d) ≫ b ≫ r ≫ c.frobeniusPower m ≫ σ := by
      rw [Category.assoc, Category.assoc, hg, ← Category.assoc t, ht, ← Category.assoc j,
        Category.assoc (j ≫ f), ← Category.assoc u (j ≫ f), hu]
      simp only [Category.assoc]
    have hq : (s ≫ u ≫ t ≫ a) ≫ p = (b ≫ r) ≫ c := by
      rw [Category.assoc, hx, ← Category.assoc l d,
        ← Category.assoc s, hs, Category.id_comp, Category.assoc]
    have hr : (s ≫ u ≫ t ≫ a) ≫ g = (b ≫ r) ≫ c.frobeniusPower m ≫ σ := by
      rw [Category.assoc, hy, ← Category.assoc s, hs, Category.id_comp, Category.assoc]
    have : SmoothOfRelativeDimension n (b ≫ r) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
    have : LocallyOfFiniteType (c.frobeniusPower m ≫ c) := by
      rw [c.frobeniusPower_over]; infer_instance
    have := LocallyOfFiniteType.of_comp this
    have : LocallyQuasiFinite (c.frobeniusPower m) := LocallyQuasiFinite.of_injective
      (fun x y h => by rwa [c.frobeniusPower_apply, c.frobeniusPower_apply] at h)
    have h := ih (b ≫ r) (c.frobeniusPower m ≫ σ) _ hq hr
    have hV := RelativeCriterion.of_section hF (b ≫ r ≫ c) d l s hs hx _ hy h
    have : QuasiCompact (u ≫ j ≫ f ≫ r ≫ c) := by
      rw [← hta, ← Category.assoc, hx]
      infer_instance
    have : QuasiCompact u := QuasiCompact.of_comp u (j ≫ f ≫ r ≫ c)
    have hA := RelativeCriterion.of_etale (j ≫ f ≫ r ≫ c) hta u hV
    have hE := hA.comp v
    rw [← Category.assoc, hv, Category.assoc] at hE
    have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ c)
    have : IsNoetherian W := ⟨⟩
    apply RelativeCriterion.of_frobeniusPower (q ≫ c) (n := m)
    apply RelativeCriterion.of_etale (q ≫ c) _ e hE
    rw [Category.assoc, ha, Scheme.Hom.frobeniusPower_over]

include hF in
/-- A nonempty smooth locus over a regular base curve suffices. The
interpolation assertion also applies to characters that need not be
unramified over the missing points of the base. -/
theorem relative_criterion (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p) (hs : ∃ V : X.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ g)) :
    RelativeCriterion p z g F (𝟙 X) := by
  have := smoothOfRelativeDimension_one_of_isCurve k d
  obtain ⟨V, ⟨x⟩, _⟩ := hs
  obtain ⟨U, hx, hU, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd d ((V.ι ≫ g) x)
  have : IsAffine U.toScheme := hU
  let O := (V.ι ≫ g) ⁻¹ᵁ U
  let b := (V.ι ≫ g) ∣_ U
  have : Smooth b := by unfold b; infer_instance
  obtain ⟨A, _, hA, _⟩ :=
    Smooth.exists_isAffineOpen_isIntegral_nhd (b ≫ U.ι ≫ d) (⟨x, hx⟩ : O.toScheme)
  have : IsAffine A.toScheme := hA
  let a := A.ι ≫ O.ι ≫ V.ι
  let t := A.ι ≫ b
  have ht : a ≫ g = t ≫ U.ι := by
    unfold a t b O
    rw [Category.assoc, Category.assoc, Category.assoc, morphismRestrict_ι]
  have ha : a ≫ p = t ≫ U.ι ≫ d := by
    rw [← hg, ← Category.assoc, ht, Category.assoc]
  have : Smooth t := by unfold t; infer_instance
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace t
  have : SmoothOfRelativeDimension 1 (U.ι ≫ d) := smoothOfRelativeDimension_comp 0 1 U.ι d
  have h := relative_test p z g F hF (U.ι ≫ d) n t U.ι a ha ht
  have : IsOpenImmersion a := by unfold a; infer_instance
  have : QuasiCompact a := QuasiCompact.of_comp a p
  apply RelativeCriterion.of_etale p (Category.id_comp _) a
  rwa [Category.comp_id]

end HigherDimensionalClassFieldTheory.Wiesend
