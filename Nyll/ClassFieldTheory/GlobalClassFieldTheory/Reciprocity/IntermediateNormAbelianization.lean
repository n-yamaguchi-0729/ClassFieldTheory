module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidueAbelianizationNaturality
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormTowerConductor

/-!
# Abelianized restriction over intermediate fields

For a finite Galois extension and an arbitrary intermediate field, this file
identifies the image of abelianized restriction with the image of the fixing
subgroup.  It then proves naturality for the ordinary idèle-class norm and
identifies its range as the Artin preimage of that abelianized fixing-subgroup
image.  No normality of the intermediate extension over the base is assumed.
-/

@[expose] public section

noncomputable section

universe u v

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K : Type u} {N : Type v}
    [Field K] [NumberField K]
    [Field N] [NumberField N]
    [Algebra K N] [IsGalois K N]

/-- Restriction from the Galois group over an intermediate field, passed to
abelianizations. -/
noncomputable def intermediateAbelianizedRestriction
    (M : IntermediateField K N) :
    Group.Abelianization Gal(N / M) →* Group.Abelianization Gal(N / K) :=
  Group.Abelianization.map
    (AlgEquiv.restrictScalarsHom K : Gal(N / M) →* Gal(N / K))

omit [NumberField K] [NumberField N] [IsGalois K N] in
/-- The image of abelianized restriction from an intermediate field is the
image of its fixing subgroup in the ambient abelianization. -/
theorem intermediateAbelianizedRestriction_range_eq_fixingSubgroup_image
    (M : IntermediateField K N) :
    (intermediateAbelianizedRestriction (K := K) (N := N) M).range =
      M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K)) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨sigma, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (_root_.commutator Gal(N / M)) q
    let tau : M.fixingSubgroup :=
      (IntermediateField.fixingSubgroupEquiv M).symm sigma
    refine ⟨tau, tau.property, ?_⟩
    change
      Group.Abelianization.of (tau : Gal(N / K)) =
        Group.Abelianization.of
          ((AlgEquiv.restrictScalarsHom K) sigma)
    rfl
  · rintro ⟨tau, htau, rfl⟩
    let sigma : Gal(N / M) :=
      IntermediateField.fixingSubgroupEquiv M ⟨tau, htau⟩
    refine ⟨Group.Abelianization.of sigma, ?_⟩
    change
      Group.Abelianization.of
          ((AlgEquiv.restrictScalarsHom K) sigma) =
        Group.Abelianization.of tau
    rfl

/-- After the surjective global norm-residue map over an intermediate field,
abelianized restriction still has exactly the fixing-subgroup image. -/
theorem
    intermediateAbelianizedRestriction_comp_globalNormResidue_range_eq_fixingSubgroup_image
    (M : IntermediateField K N) :
    ((intermediateAbelianizedRestriction (K := K) (N := N) M).comp
        (globalNormResidueAbelianizationMonoidHom M N)).range =
      M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K)) := by
  rw [MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr (globalNormResidueAbelianizationMonoidHom_surjective M N),
    ← MonoidHom.range_eq_map]
  exact intermediateAbelianizedRestriction_range_eq_fixingSubgroup_image M

/-- Ordinary idèle-class norm from an arbitrary intermediate field agrees
with restriction of the finite-Galois global norm-residue symbol after
abelianization.  No normality of the intermediate field over the base is
assumed. -/
theorem globalNormResidueAbelianization_comp_ideleClassNorm_intermediate
    (M : IntermediateField K N) :
    (globalNormResidueAbelianizationMonoidHom K N).comp
        (_root_.ideleClassNorm K M) =
      (intermediateAbelianizedRestriction (K := K) (N := N) M).comp
        (globalNormResidueAbelianizationMonoidHom M N) := by
  exact
    (globalNormResidueAbelianizationMonoidHom_norm_restriction
      K M N).symm

/-- The norm subgroup from an arbitrary intermediate field is the inverse
image, under finite-Galois global reciprocity, of the image of its fixing
subgroup in the ambient Galois abelianization. -/
theorem ideleClassNorm_range_eq_artin_preimage_abelianizedFixingSubgroup
    (M : IntermediateField K N) :
    (_root_.ideleClassNorm K M).range =
      (M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K))).comap
        (globalNormResidueAbelianizationMonoidHom K N) := by
  let f := globalNormResidueAbelianizationMonoidHom K N
  let g := globalNormResidueAbelianizationMonoidHom M N
  let r := intermediateAbelianizedRestriction (K := K) (N := N) M
  let n := _root_.ideleClassNorm K M
  have hnat :=
    globalNormResidueAbelianization_comp_ideleClassNorm_intermediate
      (K := K) (N := N) M
  have hrange :=
    intermediateAbelianizedRestriction_range_eq_fixingSubgroup_image
      (K := K) (N := N) M
  have himage : n.range.map f = r.range := by
    rw [MonoidHom.map_range, show f.comp n = r.comp g from hnat,
      MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (globalNormResidueAbelianizationMonoidHom_surjective M N),
      ← MonoidHom.range_eq_map]
  have hker : f.ker ≤ n.range := by
    rw [show f.ker = (_root_.ideleClassNorm K N).range from
      globalNormResidueAbelianizationMonoidHom_ker K N]
    exact GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_range_le_of_tower
      (K := K) (M := M) (L := N)
  change n.range = _
  rw [← hrange, ← himage]
  exact (Subgroup.comap_map_eq_self hker).symm

end Reciprocity
end GlobalClassFieldTheory
