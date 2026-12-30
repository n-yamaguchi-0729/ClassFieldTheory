/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityData
public import Nyll.ClassFieldTheory.Definitions.GlobalClassFieldTheory.FinitePlaceTensorNormSubgroup
public import Nyll.ClassFieldTheory.Definitions.NormTheorems.ExtendingAbsoluteValue
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.FinitePlaceTensorNorm
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PublicRayClassComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteReciprocityDataComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayFrobeniusRigidity
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ArithmeticNormalization
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Core
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.Factorization
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.FullModulus
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticUnramifiedPrimeArtin
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Construction
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionGroup
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.Completion.FiniteLocalization

/-!
# The finite-place ray Artin value diagram

The ray map comes from the one-place idèle class, while the local Artin map
comes from local reciprocity on the completed extension. The transport from
local automorphisms to the global Galois group is characterized on the dense
copy of `L`. Arithmetic ray values are inverse to the geometric local Artin
values under this transport.
-/

@[expose] public section

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- At every finite place, including those in the modulus, the
Frobenius-normalized ray Artin value equals the transported inverse of the
independently constructed local Artin value. The transport is injective and
has its standard action on the canonical copy of `L`; the local and ray
kernels are the actual local tensor-norm subgroup. -/
theorem exists_finitePlaceRayArtin_localValueDiagram
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    ∃ (w : ExtendingAbsoluteValue vK L)
      (halg : Algebra vK.Completion w.val.Completion),
      letI := halg
      ∃ (ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus)
        (localArtin : (v.adicCompletion K)ˣ →*
          (w.val.Completion ≃ₐ[vK.Completion] w.val.Completion))
        (transport : (w.val.Completion ≃ₐ[vK.Completion] w.val.Completion) →*
          (L ≃ₐ[K] L)),
        Continuous localArtin ∧
        Function.Surjective localArtin ∧
        Function.Injective transport ∧
        (∀ γ : L ≃ₐ[K] L,
          (∃ σ, transport σ = γ) ↔
            ∀ y : L, w.val (γ y) < 1 ↔ w.val y < 1) ∧
        localArtin.ker = finitePlaceTensorNormSubgroup K L v ∧
        (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v ∧
        (∀ (σ : w.val.Completion ≃ₐ[vK.Completion] w.val.Completion) (y : L),
          algebraMap L w.val.Completion ((transport σ) y) =
            σ (algebraMap L w.val.Completion y)) ∧
        ∀ x : (v.adicCompletion K)ˣ,
          D.artin (ι x) = (transport (localArtin x))⁻¹ := by
  intro vK
  classical
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial v
  let w : ExtendingAbsoluteValue vK L :=
    _root_.chosenFinitePlaceExtension (L := L) v
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
  let : SMul K w.val.Completion := hK.toSMul
  let halg : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  let : Algebra vK.Completion w.val.Completion := halg
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinLocalizedAlgebra v w
  let eC : E ≃ₐ[vK.Completion] w.val.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion vK hvK w
  let eAut : (E ≃ₐ[vK.Completion] E) ≃*
      (w.val.Completion ≃ₐ[vK.Completion] w.val.Completion) :=
    AlgEquiv.autCongr eC
  let localE : (v.adicCompletion K)ˣ →* (E ≃ₐ[vK.Completion] E) :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinMonoidHom v w
  let localArtin : (v.adicCompletion K)ˣ →*
      (w.val.Completion ≃ₐ[vK.Completion] w.val.Completion) :=
    eAut.toMonoidHom.comp localE
  let S := HilbertRamification.absoluteValueDecompositionGroup K w.val
  let eD : S ≃* (E ≃ₐ[vK.Completion] E) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let transport : (w.val.Completion ≃ₐ[vK.Completion] w.val.Completion) →*
      (L ≃ₐ[K] L) :=
    S.subtype.comp (eD.symm.toMonoidHom.comp eAut.symm.toMonoidHom)
  let m := GlobalClassFieldComparison.rayClassModulusToOriginal K D.modulus
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K D.modulus
  let ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.mk' m.congruenceSubgroup).comp
        (IdeleGroup.finitePlaceIdeleClass v))
  have hvalue (x : (v.adicCompletion K)ˣ) :
      D.artin (ι x) =
        GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
          K L v x :=
    (D.ideleClassArtin_apply (IdeleGroup.finitePlaceIdeleClass v x)).trans
      (DFunLike.congr_fun (open GlobalClassFieldTheory.Reciprocity in
        arithmeticGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass K L v) x)
  have hTransportInj : Function.Injective transport :=
    Subtype.coe_injective.comp (eD.symm.injective.comp eAut.symm.injective)
  have hfactor (x : (v.adicCompletion K)ˣ) :
      GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = transport (localArtin x) := by
    change S.subtype (eD.symm (localE x)) =
      S.subtype (eD.symm (eAut.symm (eAut (localE x))))
    rw [eAut.symm_apply_apply]
  have hLocalSurj : Function.Surjective localArtin := by
    intro σ
    have hσ : transport σ ∈
        (GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v).range := by
      rw [GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_range]
      exact (eD.symm (eAut.symm σ)).property
    obtain ⟨x, hx⟩ := hσ
    exact ⟨x, hTransportInj ((hfactor x).symm.trans hx)⟩
  have hTransportRange (γ : L ≃ₐ[K] L) :
      (∃ σ, transport σ = γ) ↔
        ∀ y : L, w.val (γ y) < 1 ↔ w.val y < 1 := by
    constructor
    · rintro ⟨σ, rfl⟩
      exact (eD.symm (eAut.symm σ)).property
    · intro hγ
      let δ : S := ⟨γ, hγ⟩
      refine ⟨eAut (eD δ), ?_⟩
      change S.subtype (eD.symm (eAut.symm (eAut (eD δ)))) = γ
      rw [eAut.symm_apply_apply, eD.symm_apply_apply]
      change (δ : L ≃ₐ[K] L) = γ
      rfl
  let j : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.val w.property
  have hemb (y : L) : eC (j y) = algebraMap L w.val.Completion y := by
    calc
      eC (j y) = ((j y : E) : w.val.Completion) :=
        AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion_coe
          vK hvK w (j y)
      _ = AbsoluteValue.toCompletion w.val y :=
        AbsoluteValue.toAlgebraicLocalization_apply vK w.val w.property y
      _ = algebraMap L w.val.Completion y :=
        AbsoluteValue.toCompletion_eq_algebraMap w.val y
  have hTransportEval
      (σ : w.val.Completion ≃ₐ[vK.Completion] w.val.Completion) (y : L) :
      algebraMap L w.val.Completion ((transport σ) y) =
        σ (algebraMap L w.val.Completion y) := by
    let δ : S := eD.symm (eAut.symm σ)
    have hloc : eD δ (j y) = j ((δ : L ≃ₐ[K] L) y) :=
      HilbertRamification.localizationRamificationGroups_decompositionGroupEquiv_toLocalization
        vK hvK w δ y
    calc
      algebraMap L w.val.Completion ((transport σ) y) =
          eC (j ((δ : L ≃ₐ[K] L) y)) := by
        change algebraMap L w.val.Completion ((δ : L ≃ₐ[K] L) y) = _
        exact (hemb _).symm
      _ = eC (eD δ (j y)) := congrArg eC hloc.symm
      _ = σ (eC (j y)) := by
        have hδ : eD δ = eAut.symm σ :=
          eD.apply_symm_apply _
        rw [hδ]
        change eC (eC.symm (σ (eC (j y)))) = _
        exact eC.apply_symm_apply _
      _ = σ (algebraMap L w.val.Completion y) := congrArg σ (hemb y)
  have hDiagram (x : (v.adicCompletion K)ˣ) :
      D.artin (ι x) = (transport (localArtin x))⁻¹ := by
    rw [hvalue, GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply,
      hfactor]
  have hRayKer : (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v := by
    ext x
    change D.artin (ι x) = 1 ↔ x ∈ finitePlaceTensorNormSubgroup K L v
    rw [hvalue x,
      GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply,
      inv_eq_one,
      GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
      ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := L) v]
    rfl
  have hLocalKer : localArtin.ker = finitePlaceTensorNormSubgroup K L v := by
    rw [← hRayKer, ← MonoidHom.ker_comp_of_injective localArtin transport hTransportInj]
    ext x
    change transport (localArtin x) = 1 ↔ D.artin (ι x) = 1
    rw [hDiagram, inv_eq_one]
  have hLocalKerOpen : IsOpen (localArtin.ker : Set (v.adicCompletion K)ˣ) := by
    rw [hLocalKer]
    change IsOpen ((_root_.localTensorNorm (K := K) (L := L) v).range :
      Set (v.adicCompletion K)ˣ)
    rw [finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v]
    exact _root_.chosenFinitePlaceLocalNormSubgroup_isOpen
      (K := K) (L := L) v
  have hLocalContinuous : Continuous localArtin := by
    apply continuous_of_continuousAt_one localArtin
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hLocalKerOpen.mem_nhds localArtin.ker.one_mem] with x hx
    change localArtin x = 1 at hx
    simpa only [map_one] using hx
  exact ⟨w, halg, ι, localArtin, transport,
    hLocalContinuous, hLocalSurj, hTransportInj,
    hTransportRange, hLocalKer, hRayKer, hTransportEval, hDiagram⟩

end ClassFieldTheory
