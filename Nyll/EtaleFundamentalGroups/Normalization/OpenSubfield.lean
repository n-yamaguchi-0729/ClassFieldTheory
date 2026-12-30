/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Normalization.AffineUnramifiedSubfield

/-! # Finite subfields over an open of an affine normal scheme -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

private theorem etale_baseChange_normalization {Z S X : Scheme.{u}}
    (f : Z ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (j : X ⟶ S) [IsOpenImmersion j] (a : Z ⟶ X) [QuasiCompact a] [QuasiSeparated a]
    (ha : a ≫ j = f) [Etale a.fromNormalization] :
    Etale (pullback.snd f.fromNormalization j) := by
  have h : IsPullback (𝟙 Z) a f j :=
    .of_horiz_isIso_mono ⟨(Category.id_comp f).trans ha.symm⟩
  let b := pullback.snd f j
  have he : h.isoPullback.inv ≫ a = b := h.isoPullback_inv_snd
  have hb : Etale b.fromNormalization := by
    rw [← Inertia.normalizationSourceIso_hom_fromNormalization b a h.isoPullback.symm he]
    infer_instance
  have hf : pullback.snd f.fromNormalization j =
      inv (f.normalizationPullback j) ≫ b.fromNormalization :=
    (IsIso.inv_hom_id_assoc (f.normalizationPullback j)
      (pullback.snd f.fromNormalization j)).symm.trans
        (congrArg (fun q => inv (f.normalizationPullback j) ≫ q)
          (Scheme.Hom.normalizationPullback_snd f j))
  rw [hf]
  infer_instance

variable (A F Ω : Type u) [CommRing A]
    [Field F] [Field Ω] [Algebra A F] [IsFractionRing A F]
    [Algebra F Ω] [Algebra A Ω] [IsScalarTower A F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ Spec (.of A)) [IsOpenImmersion j]
    (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
    (hp : p ≫ j = Spec.map (CommRingCat.ofHom (algebraMap A F)))

include hp in
/-- The original absolute Galois kernel fixes a finite extension if and only
if the restriction of the affine normalization to the given open is étale. -/
theorem fieldSourceKernel_le_iff_etale_openNormalization
    (E : IntermediateField F Ω) [FiniteDimensional F E] :
    (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.ker ≤ E.fixingSubgroup ↔
      Etale (pullback.snd (Spec.map (CommRingCat.ofHom
        (algebraMap A E))).fromNormalization j) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let n := Spec.map (CommRingCat.ofHom (algebraMap A E))
  have hn : (q ≫ p) ≫ j = n := by
    rw [Category.assoc, hp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A F E).symm)
  rw [fieldSourceKernel_le_fixingSubgroup_iff_exists_finiteEtale_genericFiber]
  constructor
  · rintro ⟨Y, f, hf, he, e, hs⟩
    let a := e.inv ≫ pullback.fst f p
    have H : IsPullback a q f p := by
      refine (IsPullback.of_hasPullback f p).of_iso
        e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp only [Iso.refl_hom, a, Iso.hom_inv_id_assoc, Category.comp_id]
      · simpa only [Iso.refl_hom, Category.comp_id, q] using hs.symm
      · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    have := etale_fieldSourceNormalization_of_finiteEtale_genericFiber F E p f a H
    exact etale_baseChange_normalization n j (q ≫ p) hn
  · intro h
    let b := pullback.snd n.fromNormalization j
    have : IsFinite b := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType b).mpr
      ⟨inferInstance, inferInstance⟩
    have h₁ : IsPullback n.toNormalization q n.fromNormalization (p ≫ j) := by
      rw [hp]
      exact isPullback_affineNormalization_generic A F E
    let t := pullback.lift n.toNormalization (q ≫ p)
      (n.toNormalization_fromNormalization.trans hn.symm)
    have ht : IsPullback t q b p := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
      rw [pullback.lift_fst]
      exact h₁
    exact ⟨_, b, inferInstance, h, ht.isoPullback.symm, ht.isoPullback_inv_snd⟩

end EtaleFundamentalGroups
