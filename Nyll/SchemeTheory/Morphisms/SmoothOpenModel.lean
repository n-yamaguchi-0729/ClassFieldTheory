/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.EtaleSquare
public import Nyll.SchemeTheory.Morphisms.ProperCurveReduction

/-! # Smooth completion after a purely inseparable change of the base -/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [Fintype k] {S X : Scheme.{u}}
    [IsAffine S] [IsIntegral S] [IsIntegral X] [IsAffine X]
    (r : S ⟶ Spec (.of k)) [Smooth r] (p : X ⟶ S) [SmoothOfRelativeDimension 1 p]

/-- On a nonempty base open after Frobenius one obtains a proper smooth
curve model. The chart is étale relative to the base change, and the
relative Frobenius lifts on an open of the original family. -/
theorem exists_smooth_open_model :
    ∃ (B : S.Opens) (A : X.Opens) (Y V : Scheme.{u})
        (g : Y ⟶ B.toScheme) (l : V ⟶ Y) (e : V ⟶ X) (v : A.toScheme ⟶ V) (m : ℕ),
      IsIntegral B.toScheme ∧ IsAffine B.toScheme ∧ IsIntegral A.toScheme ∧
      IsIntegral Y ∧ IsIntegral V ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧
      EtaleSquare e (l ≫ g) p (B.ι ≫ r.frobeniusPower m) ∧
      v ≫ e = A.ι ≫ (p ≫ r).frobeniusPower m := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨D, q, a, _, _, _, _, _, ha, _⟩ :=
    exists_integral_compactification_over (𝟙 S) (𝟙 S) p p rfl
  have : SmoothOfRelativeDimension 1 (a ≫ q) := ha.symm ▸ inferInstance
  obtain ⟨m, B, hb, haB, _⟩ := exists_frobenius_normalized_family r q
    (generic_fiber_dimension_of_smooth_open q a).le
  let F := r.frobeniusPower m
  let z := pullback.snd q F
  let ν := normalizationOverField k (z ≫ r)
  have : IsFinite ν := isFinite_normalizationOverField k (z ≫ r)
  obtain ⟨V, i, w, _, hi, hw, -, t, sq, ht⟩ := exists_normalized_chart r q a m
  change SmoothOfRelativeDimension 1 (i ≫ ν ≫ z) at hi
  change w ≫ i ≫ ν ≫ z = a ≫ q at hw
  change IsPullback t (i ≫ ν ≫ z) (a ≫ q) F at sq
  rw [ha] at sq ht
  have : Smooth (w ≫ i ≫ ν ≫ z) := by
    rw [hw, ha]
    exact SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨Y, g, u, A, v, _, _, _, _, hA, hg, hv⟩ :=
    exists_integral_curve_component r (ν ≫ z) i w B hb haB
  have : Nonempty A.toScheme := hA.to_subtype
  have : Nonempty B.toScheme := ⟨⟨_, hb⟩⟩
  have : IsAffine B.toScheme := haB
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ B.ι ≫ r)
  have := QuasiCompact.compactSpace_of_compactSpace (g ≫ B.ι ≫ r)
  have : IsNoetherian Y := ⟨⟩
  let l := pullback.snd i u
  let d := pullback.fst i u
  let b := pullback.lift (A.ι ≫ w) v ((Category.assoc _ _ _).trans hv.symm) (f := i) (g := u)
  have : Nonempty ↥(pullback i u) := Nonempty.map b inferInstance
  have he : d ≫ i ≫ ν ≫ z = (l ≫ g) ≫ B.ι := by
    rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc l, hg]
  refine ⟨B, A, Y, _, g, l, d ≫ t, b, m, isIntegral_of_isOpenImmersion B.ι,
    inferInstance, isIntegral_of_isOpenImmersion A.ι, inferInstance,
    isIntegral_of_isOpenImmersion l, inferInstance, inferInstance, inferInstance,
    inferInstance, (EtaleSquare.of_etale he).paste (.of_isPullback sq), ?_⟩
  rw [← Category.assoc, show b ≫ d = A.ι ≫ w from pullback.lift_fst _ _ _, Category.assoc, ht]

end AlgebraicGeometry
