/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.AmpleSectionPullback
public import Nyll.SchemeTheory.LocalGeometry.FiniteDimension
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedSection
import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

/-! # Smooth surface sections preserving all finite étale covers -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

open scoped Scheme.Modules

private theorem exists_baseChange_lefschetz_section
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Finite K]
    {X R : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (hd : 3 ≤ topologicalKrullDim X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    (a : R ⟶ (zeroScheme X L s).subscheme) (b : R ⟶ Spec (.of K))
    (h : IsPullback a b ((zeroScheme X L s).subschemeι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    let τ := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∃ i : R ⟶ pullback p τ, IsClosedImmersion i ∧
      IsPullback a i (zeroScheme X L s).subschemeι (pullback.fst p τ) ∧
      i ≫ pullback.snd p τ = b ∧ (FiniteEtale.pullback i).IsEquivalence := by
  intro τ
  let j := (zeroScheme X L s).subschemeι
  let f := pullback.fst p τ
  let q := pullback.snd p τ
  let i : R ⟶ pullback p τ := pullback.lift (a ≫ j) b ((Category.assoc a j p).trans h.w)
  have hi : i ≫ q = b := pullback.lift_snd _ _ _
  have hp : IsPullback a i j f := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p τ)
    rw [show i ≫ pullback.snd p τ = b from hi]
    exact h
  have : Module.Finite k K := .of_finite
  have : IsFinite τ := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsIntegral (pullback p τ) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hq : 3 ≤ topologicalKrullDim ↥(pullback p τ) :=
    hd.trans_eq (topologicalKrullDim_baseChange k K f q p (.of_hasPullback _ _)).symm
  exact ⟨i, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp inferInstance, hp, hi,
    FiniteEtale.isEquivalence_pullback_zeroScheme_of_isPullback q hq L hL s hp.flip⟩

/-- Every smooth geometrically integral projective variety of dimension at
least two over a finite field contains, after a constant extension of degree
prime to a prescribed integer, a smooth geometrically integral surface
through the preimage of any given finite set of closed points. Restricting
finite étale covers from the extended variety to the surface is an equivalence. -/
theorem exists_smooth_lefschetz_surface_coprime_through
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : 2 ≤ topologicalKrullDim X)
    {S : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X))
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (T : Scheme.{u}) (r : T ⟶ X) (t : T ⟶ Spec (.of K)),
        IsPullback r t p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        ∃ (Y : Scheme.{u}) (j : Y ⟶ T), IsClosedImmersion j ∧
          Smooth (j ≫ t) ∧ GeometricallyIntegral (j ≫ t) ∧ IsProjectiveMorphism (j ≫ t) ∧
          topologicalKrullDim Y = 2 ∧ (∀ x, r x ∈ S → x ∈ Set.range j) ∧
          (FiniteEtale.pullback j).IsEquivalence := by
  obtain ⟨d, he⟩ :=
    have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
    exists_nat_topologicalKrullDim p
  have h : 2 ≤ d := by
    rw [he] at hd
    exact_mod_cast hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at he
  clear hd h
  induction n generalizing k X with
  | zero =>
    refine ⟨k, inferInstance, inferInstance, inferInstance, ?_, X, 𝟙 X, p, ?_,
      X, 𝟙 X, inferInstance, ?_, ?_, ?_, ?_, fun x _ ↦ ⟨x, rfl⟩,
      FiniteEtale.isEquivalence_pullback_of_isIso (𝟙 X)⟩
    · rw [Module.finrank_self]
      exact Nat.coprime_one_left _
    · have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := Spec.map_id _
      rw [hid]
      exact IsPullback.id_horiz p
    · rw [Category.id_comp]
      infer_instance
    · rw [Category.id_comp]
      infer_instance
    · rwa [Category.id_comp]
    · simpa only [Nat.zero_add, Nat.cast_ofNat] using he
  | succ d ih =>
    obtain ⟨L, _, _, _, hL, M, _, s, hM, -, hs, hg, hpr, he', hr, -⟩ :=
      exists_smooth_ample_section_coprime_through (d := d + 1) p hp he hS hc m hm
    let τ := Spec.map (CommRingCat.ofHom (algebraMap k L))
    let f := pullback.fst p τ
    let q := pullback.snd p τ
    let j := (zeroScheme _ M s).subschemeι
    have : Module.Finite k L := .of_finite
    have : IsFinite τ :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    have hS' := (j ≫ f).finite_preimage hS
    have hc' : ∀ x ∈ (j ≫ f).base ⁻¹' S, IsClosed ({x} : Set _) :=
      fun x hx ↦ (j ≫ f).preimage_closedPoints_subset_closedPoints
        (show x ∈ (j ≫ f) ⁻¹' closedPoints X from hc _ hx)
    obtain ⟨K, fk, fin, alg, hK, R, a, b, hb, Z, u, hu, hsm, hgi, hpr', hz, hmark, hu'⟩ :=
      ih (j ≫ q) hpr hS' hc' he'
    let σ := Spec.map (CommRingCat.ofHom (algebraMap L K))
    let c := pullback.fst q σ
    let t := pullback.snd q σ
    have hq : 3 ≤ topologicalKrullDim ↥(pullback p τ) := by
      rw [topologicalKrullDim_baseChange k L f q p (.of_hasPullback _ _), he]
      exact_mod_cast Nat.le_add_left 3 d
    obtain ⟨i, hi, hpb, hit, hi'⟩ := exists_baseChange_lefschetz_section q hq M hM s a b hb
    let : Algebra k K := Algebra.compHom K (algebraMap k L)
    have : IsScalarTower k L K := .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite L K := .of_finite
    refine ⟨K, fk, fin, inferInstance, ?_, pullback q σ, c ≫ f, t, ?_, Z, u ≫ i,
      inferInstance, ?_, ?_, ?_, hz, ?_, FiniteEtale.isEquivalence_pullback_comp u i⟩
    · rw [← Module.finrank_mul_finrank k L K]
      exact Nat.Coprime.mul_left hL hK
    · have hστ : σ ≫ τ = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
        rw [← Spec.map_comp]
        rfl
      rw [← hστ]
      exact (IsPullback.of_hasPullback q σ).paste_horiz (IsPullback.of_hasPullback p τ)
    · rw [Category.assoc, hit]
      exact hsm
    · rw [Category.assoc, hit]
      exact hgi
    · rw [Category.assoc, hit]
      exact hpr'
    · intro x hx
      obtain ⟨y, hy⟩ := hr (c x) hx
      obtain ⟨w, hwy, hwx⟩ := Scheme.exists_preimage_of_isPullback hpb y x hy
      have hw : (j ≫ f) (a w) ∈ S := by
        rw [Scheme.Hom.comp_apply, hwy, hy]
        exact hx
      obtain ⟨z, hz⟩ := hmark w hw
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, hwx]⟩

end AlgebraicGeometry
