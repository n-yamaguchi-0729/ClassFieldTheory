/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion
public import Nyll.SchemeTheory.Morphisms.ExtendFromCurve
import Nyll.SchemeTheory.FunctionFields.OpenImmersion
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # A partial completion of a smooth curve relative to a base curve -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

attribute [local instance] IsVariety.toIsIntegral Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [PerfectField k] {X R : Scheme.{u}}

/-- The inverse image of the original base in the smooth completion.
Every map from a smooth partial model compatible with the base extends
into this open. In particular the construction includes constant maps. -/
theorem exists_relative_curve_completion
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (r : R ⟶ Spec (.of k)) [IsCurve k r] [SmoothOfRelativeDimension 1 r]
    (g : X ⟶ R) (e : g ≫ r = c) :
    ∃ (E : Scheme.{u}) (q : E ⟶ Spec (.of k)) (i : X ⟶ E) (a : E ⟶ R),
      IsCurve k q ∧ SmoothOfRelativeDimension 1 q ∧ IsOpenImmersion i ∧
      IsProper a ∧ i ≫ q = c ∧ i ≫ a = g ∧ a ≫ r = q ∧
      ∀ {U D : Scheme.{u}} (d : D ⟶ Spec (.of k)) [IsCurve k d]
        [SmoothOfRelativeDimension 1 d] (j : U ⟶ D) [IsOpenImmersion j] [IsIntegral U]
        (f : U ⟶ X) (b : D ⟶ R), f ≫ c = j ≫ d → j ≫ b = f ≫ g →
        ∃ l : D ⟶ E, l ≫ q = d ∧ j ≫ l = f ≫ i ∧ l ≫ a = b := by
  obtain ⟨P, p, m, _, _, _, _, hm, he⟩ := exists_smooth_curve_completion c
  obtain ⟨S, s, n, _, _, _, _, hn, _⟩ := exists_smooth_curve_completion r
  obtain ⟨u, hu, hmu⟩ := he s (g ≫ n) (by rw [Category.assoc, hn, e])
  have : IsProper (u ≫ s) := by rw [hu]; infer_instance
  have := IsProper.of_comp u s
  let i := pullback.lift g m hmu.symm
  let v := pullback.snd n u
  have hi : i ≫ v = m := pullback.lift_snd _ _ _
  have : IsOpenImmersion (i ≫ v) := by rw [hi]; infer_instance
  have := IsOpenImmersion.of_comp i v
  have : Nonempty (pullback n u : Scheme.{u}) := ⟨i (genericPoint X)⟩
  have := isIntegral_of_isOpenImmersion v
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P := ⟨⟩
  have : SmoothOfRelativeDimension 1 (v ≫ p) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (v ≫ p))
  have hq : IsCurve k (v ≫ p) :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one := by
        simpa only [Nat.cast_one] using
          topologicalKrullDim_eq_of_smoothOfRelativeDimension (v ≫ p) 1 }
  refine ⟨_, v ≫ p, i, pullback.fst n u, hq, inferInstance, inferInstance, inferInstance,
    by rw [← Category.assoc, hi, hm], pullback.lift_fst _ _ _, ?_, ?_⟩
  · rw [← hn, ← Category.assoc, pullback.condition, Category.assoc, hu]
  intro U D d _ _ j _ _ f b hf hb
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have := Smooth.isNormalIntegral_of_isIntegral d
  have := IsNormalIntegral.isNormal D
  have : IsProperVariety k p := ⟨⟩
  obtain ⟨w, hw, hj⟩ := extend_from_open_curve d p j (f ≫ m) (by rw [Category.assoc, hm, hf])
  have h : b ≫ n = w ≫ u := by
    apply ext_of_isDominant_of_isSeparated s _ j
    · rw [← Category.assoc, hb, ← Category.assoc, hj, Category.assoc, Category.assoc, hmu]
    · rw [Category.assoc, hn, Category.assoc, hu, hw]
      apply ext_of_isDominant j
      rw [← Category.assoc, hb, Category.assoc, e, hf]
  refine ⟨pullback.lift b w h, ?_, ?_, pullback.lift_fst _ _ _⟩
  · rw [← Category.assoc, show pullback.lift b w h ≫ v = w from pullback.lift_snd _ _ _, hw]
  · rw [← cancel_mono v, Category.assoc, Category.assoc, hi]
    exact (congrArg (j ≫ ·) (pullback.lift_snd b w h)).trans hj

end AlgebraicGeometry
