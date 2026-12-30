/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FractionFieldBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.SmoothBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.SmoothNormalizationPurelyInseparable
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Exponent

/-! # Normalizing a family of curves over an affine base -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {K L : Type u} [Field K] [Field L] {X Y : Scheme.{u}}

/-- Once the normalization is smooth, it stays the normalization after
an arbitrary field extension, including an inseparable one. -/
theorem smooth_normalization_of_field_baseChange
    (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (q : X ⟶ Spec (.of L)) [LocallyOfFiniteType q]
    (a : X ⟶ Y) (b : Spec (.of L) ⟶ Spec (.of K)) (h : IsPullback a q p b)
    (hp : Smooth (normalizationOverField K p ≫ p)) :
    Smooth (normalizationOverField L q ≫ q) := by
  have hb : Flat b := by
    let : Algebra K L := (Spec.preimage b).hom.toAlgebra
    have he : spectrumMap K L = b := Spec.map_preimage _
    rw [← he]
    exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) |>.1
  have : Flat a := MorphismProperty.of_isPullback h.flip hb
  have hn : IsNormal (pullback (normalizationOverField K p) a) := by
    have hs := (IsPullback.of_hasPullback (normalizationOverField K p) a).paste_vert h
    have := MorphismProperty.of_isPullback (P := @Smooth) hs hp
    have : IsNormal (Spec (.of L)) :=
      isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed L)
    exact isNormal_of_smooth (pullback.snd (normalizationOverField K p) a ≫ q)
  have hν := isPullback_normalizationSchemeMap_of_flat a
    (finite_irreducibleComponents_of_locallyOfFiniteType L q)
    (finite_irreducibleComponents_of_locallyOfFiniteType K p) hn
  exact MorphismProperty.of_isPullback (P := @Smooth) (hν.paste_vert h) hp

/-- A single finite purely inseparable extension suffices for all further
base changes. The choice of pullback square is immaterial. -/
theorem exists_smooth_normalization_factor (K : Type u) [Field K]
    (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hd : topologicalKrullDim Y ≤ 1) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E)
      (_ : IsPurelyInseparable K E),
      ∀ {F : Type u} [Field F] (b : Spec (.of F) ⟶ Spec (.of E))
        {D : Scheme.{u}} (q : D ⟶ Spec (.of F)) [LocallyOfFiniteType q] (i : D ⟶ Y),
        IsPullback i q p (b ≫ spectrumMap K E) → Smooth (normalizationOverField F q ≫ q) := by
  obtain ⟨E, _, _, _, _, hp⟩ := exists_isPurelyInseparable_smooth_normalization K p hd
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro F _ b D q _ i hi
  have h := hi.of_right' (IsPullback.of_hasPullback (spectrumMap K E) p).flip
  exact smooth_normalization_of_field_baseChange _ q _ b h hp

open IsPurelyInseparable in
/-- A power of the arithmetic Frobenius on the function field factors
through any specified finite purely inseparable extension. -/
theorem exists_frobenius_factor (k K E : Type u) [Field k] [Fintype k] [Field K] [Field E]
    [Algebra k K] [Algebra K E] [Module.Finite K E] [IsPurelyInseparable K E] :
    ∃ (n : ℕ) (b : Spec (.of K) ⟶ Spec (.of E)),
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k K ^ n).toRingHom) =
        b ≫ spectrumMap K E := by
  obtain ⟨p, _, d, hp, hd⟩ := FiniteField.card' k
  have : CharP K p := charP_of_injective_algebraMap' k p
  have : ExpChar K p := .prime hp
  let n := exponent K E
  have hn : exponent K E ≤ d.val * n := Nat.le_mul_of_pos_left n d.pos
  let g := IsPurelyInseparable.iterateFrobenius K E p hn
  refine ⟨n, Spec.map (CommRingCat.ofHom g), ?_⟩
  unfold spectrumMap
  rw [← Spec.map_comp]
  congr 1
  ext a
  change (FiniteField.frobeniusAlgHom k K ^ n) a = g (algebraMap K E a)
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, hd, ← pow_mul]
  exact (IsPurelyInseparable.iterateFrobenius_algebraMap E p hn a).symm

/-- The base change making the normalization smooth can be chosen to be
a power of Frobenius, keeping the original function field as new base. -/
theorem exists_smooth_normalization_frobenius (k K : Type u) [Field k] [Fintype k]
    [Field K] [Algebra k K] (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hd : topologicalKrullDim Y ≤ 1) :
    ∃ n : ℕ, ∀ {D : Scheme.{u}} (q : D ⟶ Spec (.of K)) [LocallyOfFiniteType q] (i : D ⟶ Y),
      IsPullback i q p
        (Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k K ^ n).toRingHom)) →
      Smooth (normalizationOverField K q ≫ q) := by
  obtain ⟨E, _, _, _, _, he⟩ := exists_smooth_normalization_factor K p hd
  obtain ⟨n, b, hb⟩ := exists_frobenius_factor k K E
  refine ⟨n, ?_⟩
  rw [hb]
  exact he b

end AlgebraicGeometry
