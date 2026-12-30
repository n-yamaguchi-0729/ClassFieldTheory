/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.NormalizedFamily

/-! # The smooth chart in a Frobenius-normalized family -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {U X S : Scheme.{u}}

/-- Normalization is unchanged on a normal open. -/
theorem exists_open_normalization_lift_of_finite
    (h : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    [IsNormal U] (j : U ⟶ X) [IsOpenImmersion j] :
    ∃ u : U ⟶ X.normalizationScheme h, IsOpenImmersion u ∧
      u ≫ X.normalization h = j := by
  let h' := finite_irreducibleComponents_of_smooth j h
  let a := normalizationSchemeMap j h' h
  have ha : IsPullback a (U.normalization h') (X.normalization h) j :=
    isPullback_normalizationSchemeMap_of_smooth j h
  have : IsIso (U.normalization h') := Scheme.isIso_normalization_of_isNormal U h'
  have : IsOpenImmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  refine ⟨inv (U.normalization h') ≫ a, inferInstance, ?_⟩
  rw [Category.assoc, ha.w, IsIso.inv_hom_id_assoc]

/-- Normalization is unchanged on a normal open. -/
theorem exists_open_normalization_lift (r : X ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    [IsNormal U] (j : U ⟶ X) [IsOpenImmersion j] :
    ∃ u : U ⟶ normalizationSchemeOverField k r, IsOpenImmersion u ∧
      u ≫ normalizationOverField k r = j := by
  exact exists_open_normalization_lift_of_finite
    (finite_irreducibleComponents_of_locallyOfFiniteType k r) j

variable [Fintype k] (r : S ⟶ Spec (.of k)) [Smooth r] (p : X ⟶ S) [IsProper p]
    (j : U ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ p)]

/-- The original chart maps into a smooth open of the normalized base
change. Its map to the base is unchanged, while its map to the old
compactification is precomposed with Frobenius. -/
theorem exists_normalized_chart (n : ℕ) :
    let f := pullback.snd p (r.frobeniusPower n)
    let ν := normalizationOverField k (f ≫ r)
    ∃ (V : Scheme.{u}) (i : V ⟶ normalizationSchemeOverField k (f ≫ r)) (a : U ⟶ V),
      IsOpenImmersion i ∧ SmoothOfRelativeDimension 1 (i ≫ ν ≫ f) ∧
        a ≫ i ≫ ν ≫ f = j ≫ p ∧
        a ≫ i ≫ ν ≫ pullback.fst p (r.frobeniusPower n) =
          ((j ≫ p) ≫ r).frobeniusPower n ≫ j ∧
        ∃ v : V ⟶ U, IsPullback v (i ≫ ν ≫ f) (j ≫ p) (r.frobeniusPower n) ∧
          a ≫ v = ((j ≫ p) ≫ r).frobeniusPower n := by
  intro f ν
  let F := r.frobeniusPower n
  let V := pullback (j ≫ p) F
  let v := pullback.fst (j ≫ p) F
  let q := pullback.snd (j ≫ p) F
  let b := pullback.lift (v ≫ j) q (by rw [Category.assoc]; exact pullback.condition)
    (f := p) (g := F)
  have hb : b ≫ f = q := pullback.lift_snd _ _ _
  have hb' : b ≫ pullback.fst p F = v ≫ j := pullback.lift_fst _ _ _
  have : IsOpenImmersion b := by
    have h : IsPullback v b j (pullback.fst p F) := IsPullback.of_bot
      (show IsPullback v (b ≫ f) (j ≫ p) F by rw [hb]; exact .of_hasPullback _ _)
      hb'.symm (.of_hasPullback _ _)
    exact MorphismProperty.of_isPullback h inferInstance
  have : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  have : IsNormal V := isNormal_of_smooth (q ≫ r)
  obtain ⟨i, _, hi⟩ := exists_open_normalization_lift (f ≫ r) b
  let t := ((j ≫ p) ≫ r).frobeniusPower n
  let a : U ⟶ V := pullback.lift t (j ≫ p)
    (Scheme.Hom.frobeniusPower_naturality ((j ≫ p) ≫ r) r (j ≫ p) n)
  have hv : a ≫ v = t := pullback.lift_fst _ _ _
  have hq : a ≫ q = j ≫ p := pullback.lift_snd _ _ _
  change i ≫ ν = b at hi
  refine ⟨V, i, a, inferInstance, ?_, ?_, ?_, v, ?_, hv⟩
  · rw [← Category.assoc, hi, hb]
    infer_instance
  · rw [← Category.assoc i, hi, hb, hq]
  · change a ≫ i ≫ ν ≫ pullback.fst p F = t ≫ j
    rw [← Category.assoc i, hi, hb', ← Category.assoc, hv]
  · rw [← Category.assoc, hi, hb]
    exact .of_hasPullback _ _

end AlgebraicGeometry
