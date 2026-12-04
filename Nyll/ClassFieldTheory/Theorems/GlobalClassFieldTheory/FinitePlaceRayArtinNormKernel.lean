module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityData
public import Nyll.ClassFieldTheory.Definitions.GlobalClassFieldTheory.FinitePlaceTensorNormSubgroup
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PublicRayClassComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteReciprocityDataComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayFrobeniusRigidity
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.Factorization
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.FullModulus
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticUnramifiedPrimeArtin
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Construction
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ArithmeticNormalization
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidue

/-!
# The local kernel of a ray-class Artin map

The local-to-ray map is constructed from a one-place idèle class.  This
statement compares the kernel of the resulting ray-class Artin map with the
determinant norm of the entire local tensor algebra, at every finite place,
including places in the modulus. The shared `FiniteReciprocityDataComparison`
owner also identifies the actual arithmetic Artin value on every idèle class.
-/

public section

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- At every finite place, including a ramified place, the ray-class Artin
map has the local tensor-norm subgroup as its kernel after the canonical
one-place map into the ray class group. -/
theorem exists_finitePlaceRayArtin_normKernel
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus,
      (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v := by
  let m := GlobalClassFieldComparison.rayClassModulusToOriginal K D.modulus
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K D.modulus
  let ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.mk' m.congruenceSubgroup).comp
        (IdeleGroup.finitePlaceIdeleClass v))
  refine ⟨ι, ?_⟩
  ext x
  change D.artin
      (e.symm (QuotientGroup.mk' m.congruenceSubgroup
        (IdeleGroup.finitePlaceIdeleClass v x))) = 1 ↔
    x ∈ finitePlaceTensorNormSubgroup K L v
  have hRay :
      D.ideleClassArtin (IdeleGroup.finitePlaceIdeleClass v x) = 1 ↔
        IdeleGroup.finitePlaceIdeleClass v x ∈ (_root_.ideleClassNorm K L).range := by
    rw [D.ideleClassArtin_apply,
      GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_apply,
      inv_eq_one,
      GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_eq_one_iff]
  have hLocal :
      IdeleGroup.finitePlaceIdeleClass v x ∈
          (_root_.ideleClassNorm K L).range ↔
        x ∈ finitePlaceTensorNormSubgroup K L v := by
    rw [← GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_ker]
    change GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom K L
        (IdeleGroup.finitePlaceIdeleClass v x) = 1 ↔ _
    have hcompat := DFunLike.congr_fun
      (GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
        (K := K) (L := L) v) x
    rw [show GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom K L
        (IdeleGroup.finitePlaceIdeleClass v x) =
          GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v x from hcompat]
    rw [(open GlobalClassFieldTheory.Reciprocity in
      chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm),
      ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := L) v]
    change x ∈ (localTensorNorm (K := K) (L := L) v).range ↔
      x ∈ finitePlaceTensorNormSubgroup K L v
    rfl
  exact hRay.trans hLocal

end ClassFieldTheory
