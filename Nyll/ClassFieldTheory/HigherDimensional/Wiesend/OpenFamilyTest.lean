/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestFamily
public import Nyll.SchemeTheory.Morphisms.OpenSubfamily
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Interpolation tests on pointed open curve families -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S A Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] (ht : IsAddTorsion T)
    (θ : Classes p →+ T) (hθ : Continuous θ)

/-- The induction concerns arbitrary test maps from affine varieties of
given dimension, including maps whose image is a proper closed subset. -/
def AffineTests (n : ℕ) : Prop :=
  ∀ {B : Scheme.{u}} [IsIntegral B] [IsAffine B]
    (q : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension n q]
    (a : B ⟶ X), a ≫ p = q → Interpolates p θ a

/-- The only inductive step needed on a pointed open family is the
case where the character vanishes along the section. -/
def OpenFamilyStep : Prop :=
  ∀ n, AffineTests p θ n →
  ∀ {S Y A : Scheme.{u}} [IsIntegral S] [IsIntegral Y] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension n r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A), s ≫ j ≫ f = 𝟙 S →
    ∀ (a : A ⟶ X), a ≫ p = j ≫ f ≫ r →
      (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
        θ (fieldClass p ((w ≫ s) ≫ a)) = 0) → Interpolates p θ a

variable [DiscreteTopology T] {n : ℕ} (step : OpenFamilyStep p θ) (ih : AffineTests p θ n)
    [IsIntegral S] [IsIntegral Y] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension n r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (a : A ⟶ X)
    (ha : a ≫ p = j ≫ f ≫ r)

include ih ha in
omit [IsIntegral Y] [QuasiCompact p] [IsSeparated r] [QuasiCompact r]
    [IsProper f] [QuasiCompact j] in
/-- After étale change, induction on the base gives a multisection
in the open along which all values vanish. -/
theorem AffineTests.exists_killed_multisection :
    ∃ (B : Scheme.{u}) (b : B ⟶ S) (s : B ⟶ A), IsIntegral B ∧ IsAffine B ∧
      Etale b ∧ s ≫ j ≫ f = b ∧
      ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B),
        θ (fieldClass p ((w ≫ s) ≫ a)) = 0 := by
  have : Smooth r := SmoothOfRelativeDimension.smooth n r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨U, _, B, b, s, _, _, _, _, hs⟩ := exists_finiteEtale_multisection r (j ≫ f)
  obtain ⟨D, _, hd, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd
    (b ≫ U.ι ≫ r) (Classical.arbitrary B)
  have : IsAffine D.toScheme := hd
  let u := D.ι ≫ b ≫ U.ι
  let v := D.ι ≫ s
  have hv : v ≫ j ≫ f = u := by rw [show v = D.ι ≫ s from rfl, Category.assoc, hs]
  have : Etale u := by unfold u; infer_instance
  have := smoothOfRelativeDimension_comp 0 n u r
  have : SmoothOfRelativeDimension n (u ≫ r) := by simpa only [zero_add] using this
  have hi : (v ≫ a) ≫ p = u ≫ r := by
    rw [Category.assoc, ha, ← hv]
    simp only [Category.assoc]
  obtain ⟨W, _, he⟩ := (ih (u ≫ r) (v ≫ a) hi).exists_cover
  have := connectedSpace_left_of_isConnected W
  let e : W.left ⟶ D := W.hom
  have : IsFiniteEtale e := W.prop
  have := isIntegral_of_smooth_of_preconnectedSpace (e ≫ u ≫ r)
  have : IsAffine W.left := isAffine_of_isAffineHom e
  refine ⟨_, e ≫ u, e ≫ v, inferInstance, inferInstance, inferInstance,
    by rw [Category.assoc, hv], ?_⟩
  intro F _ _ w
  rw [← Category.assoc w e]
  exact (he (w ≫ e)).mpr ⟨w, rfl⟩

include ht hθ step ih ha in
omit [IsIntegral Y] in
/-- Choose the multisection inside the given open and apply induction
on its base before killing the resulting character by a finite cover. -/
theorem OpenFamilyStep.geometric [GeometricallyConnected f] : Interpolates p θ a := by
  have : Smooth r := SmoothOfRelativeDimension.smooth n r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  obtain ⟨B, b, s, _, _, _, hs, hσ⟩ := ih.exists_killed_multisection p θ r f j a ha
  have : SmoothOfRelativeDimension n (b ≫ r) := by
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
  obtain ⟨Y', V, m, l, g, t, _, _, _, _, _, _, _, _, hm, ht', hte⟩ :=
    exists_pointed_open_change r f j b s hs
  apply interpolates_of_etale_test p ht θ hθ (j ≫ f ≫ r) a ha m
  apply step n ih (b ≫ r) g l t ht' (m ≫ a)
  · rw [Category.assoc, ha, ← Category.assoc j, ← Category.assoc, hm, Category.assoc,
      Category.assoc]
  intro F _ _ w
  rw [← Category.assoc _ m, Category.assoc w, hte]
  exact hσ w

include ht hθ step ih ha in
/-- Before choosing a multisection the geometric fibres may have
several components. We may pass to a single component étale locally. -/
theorem OpenFamilyStep.family : Interpolates p θ a := by
  have : Smooth r := SmoothOfRelativeDimension.smooth n r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  obtain ⟨Y', V, D, e, l, g, b, _, _, _, _, _, _, _, _, _, _, _, he⟩ :=
    exists_geometric_open_subfamily r f j
  have : SmoothOfRelativeDimension n (b ≫ r) := by
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
  apply interpolates_of_etale_test p ht θ hθ (j ≫ f ≫ r) a ha e
  apply OpenFamilyStep.geometric p ht θ hθ step ih (b ≫ r) g l (e ≫ a)
  rw [Category.assoc, ha, ← Category.assoc j, ← Category.assoc, he, Category.assoc, Category.assoc]

end HigherDimensionalClassFieldTheory.Wiesend
