/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.CompositumEmbedding
public import Nyll.ClassFieldTheory.KroneckerWeber.GlobalCompositumCyclotomicTarget
public import Nyll.ClassFieldTheory.RamificationTheory.HilbertRamification.PadicLocalizationCanonicalValuation
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# The left-factor ring embedding for the global compositum

The chosen localization remains internal to the proof.  The
public statement mentions only a ring embedding from `L` to the common
local cyclotomic target, so elaborating its type never unfolds completion
or transported-algebra instances.  Rational linearity is added separately
in the global-factor file by `map_ratCast`.
-/

@[expose] public section

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory
open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- A ring embedding of `L` into the common local cyclotomic target which
pulls the canonical target absolute value back to the chosen `p`-adic place.
Its factorization through the chosen localization is retained in the proof,
without exposing that expensive localization type in this declaration. -/
noncomputable def kroneckerWeberGlobalLeftRingEmbeddingProperty
    (p : Nat.Primes) : Prop := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hN : 0 < N := kroneckerWeberLocalCompositumOrder_pos (L := L) p
  letI : NeZero N := ⟨hN.ne'⟩
  let T := CyclotomicField N ℚ_[p.val]
  letI : FiniteDimensional ℚ_[p.val] T :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.val] T
  let w := kroneckerWeberPadicExtension (L := L) p.val
  exact ∃ i : L →+* T, ∀ x : L,
    padicFiniteExtensionAbsoluteValue p.val T (i x) = w.val x

/-- The global field admits a ring embedding into the common local target
which preserves the chosen `p`-adic place. -/
theorem kroneckerWeberGlobalLeftRingEmbedding
    (p : Nat.Primes) :
    kroneckerWeberGlobalLeftRingEmbeddingProperty (L := L) p := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let w := kroneckerWeberPadicExtension (L := L) p.val
  let vK := Rat.AbsoluteValue.padic p.val
  let _ : Field vK.Completion := inferInstance
  let _ : Field w.val.Completion := inferInstance
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.val
  let _ : SMul ℚ w.val.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.val w.property
  let E := AbsoluteValue.algebraicLocalization vK w.val w.property
  let hE : Field E := inferInstance
  let hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p.val
  let hQpE : Algebra ℚ_[p.val] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p.val] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  let _ : Module.Finite vK.Completion E :=
    globalPadicLocalizationModuleFinite p.val L w
  let _ : Algebra ℚ_[p.val] vK.Completion := e.symm.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ_[p.val] vK.Completion E :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      exact transportedAlgebraAlongRingEquiv_algebraMap e x)
  let _ : Module.Finite ℚ_[p.val] vK.Completion :=
    FiniteDimensional.of_surjective
      (Algebra.linearMap ℚ_[p.val] vK.Completion) e.symm.surjective
  let _ : Module.Finite ℚ_[p.val] E := Module.Finite.trans vK.Completion E
  let u :=
    (p.val ^ kroneckerWeberLocalUnramifiedDegree (L := L) p - 1) *
      p.val ^ kroneckerWeberLocalRamificationExponent (L := L) p
  let N := kroneckerWeberLocalCompositumOrder (L := L) p
  have hu : 0 < u := by
    apply Nat.mul_pos
    · exact Nat.sub_pos_of_lt
        (one_lt_pow₀ p.property.one_lt
          (kroneckerWeberLocalUnramifiedDegree_pos (L := L) p).ne')
    · exact pow_pos p.property.pos _
  have hN : 0 < N :=
    kroneckerWeberLocalCompositumOrder_pos (L := L) p
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ : FiniteDimensional ℚ_[p.val] (CyclotomicField N ℚ_[p.val]) :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ_[p.val]
      (CyclotomicField N ℚ_[p.val])
  have hi := kroneckerWeberLocalCyclotomicEmbedding (L := L) p
  change Nonempty (E →ₐ[ℚ_[p.val]] CyclotomicField u ℚ_[p.val]) at hi
  obtain ⟨i⟩ := hi
  let iup : CyclotomicField u ℚ_[p.val] →ₐ[ℚ_[p.val]]
      CyclotomicField N ℚ_[p.val] :=
    cyclotomicFieldEmbeddingOfDvd ℚ_[p.val] u N hu hN
      (kroneckerWeberLocalStructuredOrder_dvd_compositumOrder
        (L := L) p)
  let ilocal : E →ₐ[ℚ_[p.val]] CyclotomicField N ℚ_[p.val] :=
    iup.comp i
  let iGlobal : L →+* CyclotomicField N ℚ_[p.val] :=
    ilocal.toRingHom.comp (AbsoluteValue.toAlgebraicLocalization vK w.val w.property)
  have hAbsolute := globalPadicLocalizationAbsoluteValue_eq_canonical p.val L w
  change AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.val w.property =
    padicFiniteExtensionAbsoluteValue p.val E at hAbsolute
  refine ⟨iGlobal, ?_⟩
  intro x
  change padicFiniteExtensionAbsoluteValue p.val
      (CyclotomicField N ℚ_[p.val])
        (ilocal (AbsoluteValue.toAlgebraicLocalization vK w.val w.property x)) = w.val x
  calc
    padicFiniteExtensionAbsoluteValue p.val
        (CyclotomicField N ℚ_[p.val])
          (ilocal (AbsoluteValue.toAlgebraicLocalization vK w.val w.property x)) =
        padicFiniteExtensionAbsoluteValue p.val E
          (AbsoluteValue.toAlgebraicLocalization vK w.val w.property x) :=
      padicFiniteExtensionAbsoluteValue_algHom p.val ilocal _
    _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.val w.property
        (AbsoluteValue.toAlgebraicLocalization vK w.val w.property x) := by
      rw [hAbsolute]
    _ = w.val x :=
      AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.val w.property x

end KroneckerWeber

end
