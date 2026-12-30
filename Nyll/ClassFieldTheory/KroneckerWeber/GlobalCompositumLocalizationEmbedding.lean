/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ClassFieldTheory.KroneckerWeber.GlobalCompositumValuedEmbedding
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# Embedding the localized global compositum in the common cyclotomic target

The synchronized global embedding is an isometry for the pulled-back place.
It therefore extends to completions.  Compatibility on the completed base
identifies the restriction to the chosen localization as a genuine
`ℚ_p`-algebra embedding into the same common cyclotomic target.
-/

@[expose] public section

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The actual embedding type, named one layer before taking `Nonempty` so
later theorem declarations do not normalize the localization construction. -/
noncomputable def kroneckerWeberGlobalCompositumLocalizationAlgHom
    (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) : Type := by
  let M := kroneckerWeberCompositumField L
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  exact globalPadicLocalizationCyclotomicAlgHom p.val M wM N

/-- The localized global compositum embeds into the common local cyclotomic
target at every ramified prime. -/
theorem kroneckerWeberGlobalCompositumLocalizationEmbedding
    (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    Nonempty
      (kroneckerWeberGlobalCompositumLocalizationAlgHom
        (L := L) p hp) := by
  let M := kroneckerWeberCompositumField L
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hN : 0 < N := kroneckerWeberLocalCompositumOrder_pos (L := L) p
  let _ : NeZero N := ⟨hN.ne'⟩
  let T := CyclotomicField N ℚ_[p.val]
  let _ : Field T := inferInstance
  let _ : FiniteDimensional ℚ_[p.val] T :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.val] T
  let W :=
    kroneckerWeberGlobalValuedCompositumEmbeddingData (L := L) p hp
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let vK := Rat.AbsoluteValue.padic p.val
  let aT := padicFiniteExtensionAbsoluteValue p.val T
  have hW : ∀ x : M, aT (W.embedding x) = wM.val x := by
    intro x
    rfl
  let _ : CompleteSpace (WithAbs aT) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue aT
      (padicFiniteExtensionAbsoluteValue_complete p.val T)
  let F : wM.val.Completion →+* WithAbs aT :=
    AbsoluteValue.completionMapToCompleteTarget
      wM.val aT W.embedding.toRingHom hW
  let _ : Field vK.Completion := inferInstance
  let _ : Field wM.val.Completion := inferInstance
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) wM.val
  let _ : SMul ℚ wM.val.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK wM.val wM.property
  let E := AbsoluteValue.algebraicLocalization vK wM.val wM.property
  let hE : Field E := inferInstance
  let hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p.val
  let _ : Algebra ℚ_[p.val] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p.val] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  let g : vK.Completion →+* WithAbs aT :=
    (WithAbs.equiv aT).symm.toRingHom.comp
      ((algebraMap ℚ_[p.val] T).comp e.toRingHom)
  have hgNorm (x : vK.Completion) : ‖g x‖ = ‖x‖ := by
    change aT (algebraMap ℚ_[p.val] T (e x)) = ‖x‖
    rw [padicFiniteExtensionAbsoluteValue_extends]
    change ‖padicAbsoluteValueCompletionRingHom p.val x‖ = ‖x‖
    exact
      (padicAbsoluteValueCompletionRingHom_isometry p.val).norm_map_of_map_zero
        (map_zero (padicAbsoluteValueCompletionRingHom p.val)) x
  have hg : Isometry g :=
    AddMonoidHomClass.isometry_of_norm g hgNorm
  have hbase (x : vK.Completion) :
      F (AbsoluteValue.completionMap vK wM.val wM.property x) = g x := by
    have hcomp :
        F.comp (AbsoluteValue.completionMap vK wM.val wM.property) = g := by
      change
        (AbsoluteValue.completionMapToCompleteTarget
          wM.val aT W.embedding.toRingHom hW).comp
            (AbsoluteValue.completionMap vK wM.val wM.property) = g
      apply
        AbsoluteValue.completionMapToCompleteTarget_comp_completionMap_eq_of_coe_eq
          vK wM.val wM.property aT W.embedding.toRingHom hW g hg.continuous
      intro q
      dsimp only [g, RingHom.comp_apply]
      apply congrArg (WithAbs.equiv aT).symm
      rw [← AbsoluteValue.toCompletion_eq_algebraMap vK q, AbsoluteValue.toCompletion_apply]
      change W.embedding (algebraMap ℚ M q) =
        algebraMap ℚ_[p.val] T
          (e (((WithAbs.equiv vK).symm q : WithAbs vK) :
            vK.Completion))
      rw [W.embedding.commutes]
      have he : e (((WithAbs.equiv vK).symm q : WithAbs vK) :
          vK.Completion) = padicAbsoluteValueBaseMap p.val
            ((WithAbs.equiv vK).symm q) := by
        change padicAbsoluteValueCompletionRingHom p.val
            (((WithAbs.equiv vK).symm q : WithAbs vK) : vK.Completion) = _
        exact padicAbsoluteValueCompletionRingHom_coe p.val _
      have hq : algebraMap ℚ T q =
          algebraMap ℚ_[p.val] T
            (padicAbsoluteValueBaseMap p.val ((WithAbs.equiv vK).symm q)) := by
        change algebraMap ℚ T q =
          algebraMap ℚ_[p.val] T
            (((WithAbs.equiv vK) ((WithAbs.equiv vK).symm q) : ℚ) : ℚ_[p.val])
        rw [RingEquiv.apply_symm_apply]
        exact (IsScalarTower.algebraMap_apply ℚ ℚ_[p.val] T q).symm
      exact hq.trans (congrArg (algebraMap ℚ_[p.val] T) he.symm)
    exact DFunLike.congr_fun hcomp x
  let iRing : E →+* T :=
    (WithAbs.equiv aT).toRingHom.comp
      (F.comp E.val.toRingHom)
  change Nonempty (E →ₐ[ℚ_[p.val]] T)
  refine ⟨
    { __ := iRing
      commutes' := ?_ }⟩
  intro q
  change (WithAbs.equiv aT)
      (F (AbsoluteValue.completionMap vK wM.val wM.property (e.symm q))) =
    algebraMap ℚ_[p.val] T q
  rw [hbase]
  change algebraMap ℚ_[p.val] T (e (e.symm q)) =
    algebraMap ℚ_[p.val] T q
  rw [e.apply_symm_apply]

end KroneckerWeber

end
