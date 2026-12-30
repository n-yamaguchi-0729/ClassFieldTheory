/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Normalization.OpenSubfield
public import Nyll.SchemeTheory.Etale.UnramifiedOpen

/-! # The absolute Galois kernel over an open, tested at the primes of an integral closure -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

private theorem etale_pullback_congr {R S T X : Scheme.{u}} (f : R ⟶ T) (g : S ⟶ T)
    (j : X ⟶ T) (e : R ≅ S) (he : e.hom ≫ g = f) :
    Etale (pullback.snd f j) ↔ Etale (pullback.snd g j) := by
  let u := pullback.map f j g j e.hom (𝟙 _) (𝟙 _)
    (by rw [he, Category.comp_id]) (by simp only [Category.comp_id, Category.id_comp])
  have hu : u ≫ pullback.snd g j = pullback.snd f j := by
      simp only [limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app, Category.comp_id, u]
  constructor
  · intro h
    rw [← IsIso.inv_hom_id_assoc u (pullback.snd g j), hu]
    infer_instance
  · intro h
    rw [← hu]
    infer_instance

variable (A F Ω : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Field Ω] [Algebra A F] [IsFractionRing A F]
    [Algebra F Ω] [Algebra A Ω] [IsScalarTower A F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ Spec (.of A)) [IsOpenImmersion j]
    (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
    (hp : p ≫ j = Spec.map (CommRingCat.ofHom (algebraMap A F)))

omit [IsDomain A] [IsIntegrallyClosed A] in
include hp in
/-- The generic kernel criterion in a prescribed integral closure. -/
theorem fieldSourceKernel_le_iff_etale_openIntegralClosure
    (E : IntermediateField F Ω) [FiniteDimensional F E]
    (B : Type u) [CommRing B] [Algebra A B] [Algebra B E]
    [IsScalarTower A B E] [IsIntegralClosure B A E] :
    (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.ker ≤ E.fixingSubgroup ↔
      Etale (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B))) j) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let n := Spec.map (CommRingCat.ofHom (algebraMap A E))
  let r := IsIntegralClosure.equiv A B E (integralClosure A E)
  let e := specNormalizationIso A E ≪≫ Scheme.Spec.mapIso r.toRingEquiv.toCommRingCatIso.op
  have he : e.hom ≫ g = n.fromNormalization := by
    rw [Iso.trans_hom, Category.assoc, ← specNormalizationIso_hom_base A E]
    congr 1
    change Spec.map (CommRingCat.ofHom r.toRingHom) ≫ g = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext r.commutes))
  exact (fieldSourceKernel_le_iff_etale_openNormalization A F Ω j p hp E).trans
    (etale_pullback_congr n.fromNormalization g j e he)

include hp in
/-- For any realization of the integral closure, test only primes over
the chosen open. The base and its extension are kept in their original rings. -/
theorem fieldSourceKernel_le_iff_unramified_open
    (E : IntermediateField F Ω) [FiniteDimensional F E]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Algebra B E]
    [IsScalarTower A B E] [IsIntegralClosure B A E] [Module.Finite A B] :
    (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.ker ≤ E.fixingSubgroup ↔
      ∀ y : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap A B) y ∈ Set.range j →
        Algebra.IsUnramifiedAt A y.asIdeal := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let n := Spec.map (CommRingCat.ofHom (algebraMap A E))
  have hge : Etale (pullback.snd g j) ↔
      FormallyUnramified (pullback.fst g j ≫ g) := by
    constructor
    · intro h
      rw [pullback.condition]
      infer_instance
    · intro h
      let a := Spec.map (CommRingCat.ofHom (algebraMap B E))
      let q := Spec.map (CommRingCat.ofHom (algebraMap F E))
      have ha : a ≫ g = (q ≫ p) ≫ j := by
        rw [Category.assoc, hp, ← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext
          ((IsScalarTower.algebraMap_eq A B E).symm.trans (IsScalarTower.algebraMap_eq A F E)))
      let t := pullback.lift a (q ≫ p) ha
      have : Nonempty (pullback g j : Scheme) := ⟨t (IsLocalRing.closedPoint E)⟩
      have : IsIntegral (pullback g j) := isIntegral_of_isOpenImmersion (pullback.fst g j)
      have : IsDominant n := by
        rw [isDominant_iff]
        change DenseRange (PrimeSpectrum.comap (algebraMap A E))
        refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_
        have hi : Function.Injective (algebraMap A E) := by
          rw [IsScalarTower.algebraMap_eq A F E]
          exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
        exact bot_le
      have : IsDominant (t ≫ pullback.fst g j ≫ g) := by
        rw [← Category.assoc, pullback.lift_fst, ← Spec.map_comp]
        have hg : a ≫ g = n := by
          rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A B E).symm)
        rw [← Spec.map_comp] at hg
        rw [hg]
        infer_instance
      have := IsDominant.of_comp t (pullback.fst g j ≫ g)
      have : LocallyOfFiniteType g := (HasRingHomProperty.Spec_iff
        (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
      have het := etale_of_dominant_unramified (pullback.fst g j ≫ g)
      rw [pullback.condition] at het
      exact Etale.of_comp (pullback.snd g j) j
  rw [fieldSourceKernel_le_iff_etale_openIntegralClosure A F Ω j p hp E B, hge,
    SchemeTheory.formallyUnramified_open_iff, IsOpenImmersion.range_pullbackFst]
  rfl

end EtaleFundamentalGroups
