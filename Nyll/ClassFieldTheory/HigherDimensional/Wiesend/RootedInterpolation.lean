/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RadicalFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalInduction
public import Nyll.SchemeTheory.Morphisms.SmoothOpenModel
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FrobeniusPower

/-! # Interpolation on a chart carrying roots of the boundary equations -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X S A Y B V : Scheme.{u}}
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    {d n : ℕ} (ih : AffineTests (j ≫ f ≫ r) θ d)
    (hn : IsUnit (n : k)) (hpow : ∀ a, n • θ a = 0)
    [IsIntegral B] [IsIntegral V]
    (b : B ⟶ S) (q : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension d q]
    [IsSeparated q] [QuasiCompact q] (hb : b ≫ r = q)
    (g : Y ⟶ B) [IsProper g] [SmoothOfRelativeDimension 1 g]
    (l : V ⟶ Y) [IsOpenImmersion l] [QuasiCompact l]
    (e : V ⟶ A) (he : EtaleSquare e (l ≫ g) (j ≫ f) b)
    (hr : BoundaryRoots f j (e ≫ j) n)

include ht hθ ih hn hpow hb he hr

private theorem geometric_rooted_chart [GeometricallyConnected g] :
    Interpolates (j ≫ f ≫ r) θ e := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : NeZero n := ⟨fun h => hn.ne_zero (by rw [h, Nat.cast_zero])⟩
  have h : e ≫ j ≫ f ≫ r = l ≫ g ≫ q := by
    rw [← Category.assoc j, ← Category.assoc, he.w, Category.assoc, hb, Category.assoc]
  have : LocallyOfFiniteType (e ≫ j ≫ f ≫ r) := by rw [h]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  apply interpolates_of_mapClasses (j ≫ f ≫ r) (l ≫ g ≫ q) e h ht θ hθ
  apply etaleTrivial_of_unramified_fibres q g l ht _ (hθ.comp (continuous_mapClasses _ _ _ _))
    (ih.map _ _ _ _ h)
    (verticalUnits_of_boundary_roots r f j ht θ hθ hn hpow b q g l e h he hr) n
  exact fun a => hpow _

/-- After extracting the roots we may again take an étale base change
and select just one geometric component of the new family. -/
theorem interpolates_rooted_chart [IsIntegral Y] :
    Interpolates (j ≫ f ≫ r) θ e := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have h : e ≫ j ≫ f ≫ r = l ≫ g ≫ q := by
    rw [← Category.assoc j, ← Category.assoc, he.w, Category.assoc, hb, Category.assoc]
  have : LocallyOfFiniteType (e ≫ j ≫ f ≫ r) := by rw [h]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  obtain ⟨Z, W, D, a, o, u, m, _, _, _, _, _, _, _, _, _, _, _, ha⟩ :=
    exists_geometric_open_subfamily q g l
  have : SmoothOfRelativeDimension d (m ≫ q) := by
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d m q
  apply interpolates_of_etale_test _ ht θ hθ (l ≫ g ≫ q) e h a
  have ha' : EtaleSquare a (o ≫ u) (l ≫ g) m :=
    .of_etale (ha.trans (Category.assoc ..).symm)
  apply geometric_rooted_chart r f j ht θ hθ ih hn hpow (m ≫ b) (m ≫ q)
    (by rw [Category.assoc, hb]) u o _ (ha'.paste he)
  rw [Category.assoc]
  exact hr.precomp a

omit hb he hr

/-- For an invertible exponent one application of Kummer extraction
and a smooth model suffice. The descent across Frobenius uses the
original affine chart, before any changes to the compactification. -/
theorem interpolates_split_invertible [IsIntegral S] [IsAffine S]
    [IsIntegral X] [IsIntegral A] [SmoothOfRelativeDimension d r]
    (hs : HasSplitBoundary f j) : Interpolates (j ≫ f ≫ r) θ (𝟙 A) := by
  let := Fintype.ofFinite k
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨E, i, _, _, _, hroot⟩ := exists_boundary_roots f j r hs hn
  let p := i ≫ j ≫ f
  have : SmoothOfRelativeDimension 1 p := by
    unfold p
    rw [← Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 _ _
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨D, U, Z, W, g, l, e, v, m, _, _, _, _, _, _, _, _, _, sq, hv⟩ :=
    exists_smooth_open_model r p
  have : SmoothOfRelativeDimension d (D.ι ≫ r) := by
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d D.ι r
  have se : EtaleSquare i p (j ≫ f) (𝟙 S) := .of_etale (Category.comp_id _).symm
  have se' := sq.paste se
  rw [Category.comp_id] at se'
  have h := interpolates_rooted_chart r f j ht θ hθ ih hn hpow
    (D.ι ≫ r.frobeniusPower m) (D.ι ≫ r) (by rw [Category.assoc, r.frobeniusPower_over])
    g l (e ≫ i) se' (by rw [Category.assoc]; exact hroot.precomp _)
  apply interpolates_of_etale _ ht θ hθ (U.ι ≫ i)
  apply Interpolates.of_frobeniusPower _ (U.ι ≫ p ≫ r) (U.ι ≫ i) (n := m)
  have hd : (U.ι ≫ p ≫ r).frobeniusPower m ≫ U.ι ≫ i = v ≫ e ≫ i := by
    rw [← Category.assoc, Scheme.Hom.frobeniusPower_naturality, ← hv, Category.assoc]
  rw [hd]
  exact h.comp v

end HigherDimensionalClassFieldTheory.Wiesend
