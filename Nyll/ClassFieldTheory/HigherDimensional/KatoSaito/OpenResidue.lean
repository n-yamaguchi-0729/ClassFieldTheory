/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenPointedChart

/-! # Closed-point germs and localization on the base -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ Y)
    {V W : Y.Etale}

theorem agreeAt_iff_iso {A B : Type u} [Field A] [Field B]
    (e : CommRingCat.of B ≅ CommRingCat.of A) (x : Spec (.of B) ⟶ X)
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (a b : F.obj.obj (op (baseObject X))) :
    AgreeAt F (Spec.map e.hom ≫ x) a b ↔ AgreeAt F x a b := by
  constructor
  · intro h
    have h' := h.changeField (Spec.map e.inv)
    erw [← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp] at h'
    exact h'
  · exact fun h => h.changeField _

theorem agreeAtPoint_iff_open (x : Y)
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (a b : F.obj.obj (op (baseObject X))) :
    AgreeAtPoint F (j x) a b ↔ AgreeAt F (Y.fromSpecResidueField x ≫ j) a b := by
  let e := asIso (j.residueFieldMap x)
  have h := agreeAt_iff_iso e
    (X.fromSpecResidueField (j x)) (F := F) a b
  dsimp only [e, asIso_hom] at h
  erw [j.SpecMap_residueFieldMap_fromSpecResidueField x] at h
  exact h.symm

theorem agreeAtPoint_iff_affine {R : Type u} [CommRing R]
    (i : Spec (.of R) ⟶ X) [IsOpenImmersion i] (x : PrimeSpectrum R)
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (a b : F.obj.obj (op (baseObject X))) :
    AgreeAtPoint F (i x) a b ↔
      AgreeAt F (Spec.map (CommRingCat.ofHom (algebraMap R x.asIdeal.ResidueField)) ≫ i) a b := by
  refine (agreeAtPoint_iff_open i x (F := F) a b).trans ?_
  have h := agreeAt_iff_iso (Scheme.Spec.residueFieldIso (.of R) x).symm
    (Spec.map (CommRingCat.ofHom (algebraMap R x.asIdeal.ResidueField)) ≫ i) (F := F) a b
  dsimp only [Iso.symm_hom] at h
  erw [← Category.assoc, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) x] at h
  exact h

variable [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    [IsSchemeTheoreticallyDominant (p ≫ j)] [QuasiCompact (p ≫ j)]
    (I : X.IdealSheafData)

theorem agreeAt_scalar_zero_iff {L : Type u} [Field L] (x : Spec (.of L) ⟶ Y)
    (a : Additive Kˣ) :
    AgreeAt (divisorSheaf (p ≫ j) I) (x ≫ j)
        (scalarDivisor (p ≫ j) I (baseObject X) a) 0 ↔
      AgreeAt (divisorSheaf p (I.comap j)) x
        (scalarDivisor p (I.comap j) (baseObject Y) a) 0 := by
  constructor
  · rintro ⟨W, r, y, hy, hr⟩
    obtain ⟨T, f, z, hz⟩ := exists_refinement j x r y hy
    let t := (baseObject_isTerminal Y).from T
    refine ⟨T, t, z, by rw [over_base_left, hz], ?_⟩
    rw [scalarDivisor_map, map_zero, ← scalar_zero_iff_open j p I,
      ← scalarDivisor_map (p ≫ j) I (f ≫ r), op_comp, (divisorSheaf (p ≫ j) I).obj.map_comp,
      ConcreteCategory.comp_apply, hr, map_zero, map_zero]
  · rintro ⟨T, f, z, hz, hf⟩
    let r := (baseObject_isTerminal X).from (test j T)
    rw [over_base_left] at hz
    refine ⟨test j T, r, z, ?_, ?_⟩
    · rw [over_base_left]
      change z ≫ T.hom ≫ j = x ≫ j
      rw [← Category.assoc, hz]
    · rw [scalarDivisor_map, map_zero, scalar_zero_iff_open]
      rwa [scalarDivisor_map, map_zero] at hf

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
