/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.Filtration
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Complete
public import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Principal units and ideal powers under valuation normalization

Normalizing the value group preserves the integer ring, every maximal-ideal
power, and every principal-unit group, with the same underlying field elements.
-/

@[expose] public section

noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel
open _root_.LocalFieldTheory.IsNonarchimedeanLocalField
open DiscreteValuationField.MultiplicativeIntegerValuation (completeDVFOfWithZeroValuation)
open DiscreteValuationField.CompleteDVF (higherPrincipalUnitGroup)

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Normalization identifies the actual maximal-ideal powers by the identity
on their underlying field elements. -/
def localIntegerValuationIdealPowEquiv (n : ℕ) :
    let F := completeDVFOfWithZeroValuation (localIntegerValuation K)
    (F.maximalIdeal ^ n : Ideal F.valuationSubring) ≃+ (𝓂[K] ^ n : Ideal 𝒪[K]) := by
  intro F
  let e : F.valuationSubring ≃+* 𝒪[K] :=
    localIntegerValuationSubringEquiv K
  refine
    { toFun := fun x => ⟨e x.val, ?_⟩
      invFun := fun x => ⟨e.symm x.val, ?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val) }
  · exact (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff e n x.val).2 x.property
  · exact (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff e.symm n x.val).2 x.property

/-- The ideal-power equivalence preserves field values. -/
@[simp]
theorem localIntegerValuationIdealPowEquiv_apply_coe (n : ℕ)
    (x : ((completeDVFOfWithZeroValuation (localIntegerValuation K)).maximalIdeal ^ n :
      Ideal (completeDVFOfWithZeroValuation (localIntegerValuation K)).valuationSubring)) :
    ((localIntegerValuationIdealPowEquiv K n x).val : K) = (x.val : K) :=
  rfl

/-- The inverse ideal-power equivalence preserves field values. -/
@[simp]
theorem localIntegerValuationIdealPowEquiv_symm_apply_coe (n : ℕ)
    (x : (𝓂[K] ^ n : Ideal 𝒪[K])) :
    (((localIntegerValuationIdealPowEquiv K n).symm x).val : K) = (x.val : K) :=
  rfl

/-- Normalized principal units identify with the standard subgroup of field
units, without changing any field element. -/
def localIntegerValuationPrincipalUnitsEquiv (n : ℕ) :
    let F := completeDVFOfWithZeroValuation (localIntegerValuation K)
    higherPrincipalUnitGroup F n ≃* fieldPrincipalUnits K n := by
  intro F
  let e : F.valuationSubring ≃+* 𝒪[K] :=
    localIntegerValuationSubringEquiv K
  let eU := Units.mapEquiv e.toMulEquiv
  have hmem (x : F.valuationSubringˣ) :
      eU x ∈ principalUnits K n ↔ x ∈ higherPrincipalUnitGroup F n := by
    change e x.val - 1 ∈
        IsLocalRing.maximalIdeal 𝒪[K] ^ n ↔ _
    rw [← e.map_one, ← e.map_sub]
    exact ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff e n _
  let eP : higherPrincipalUnitGroup F n ≃* principalUnits K n :=
    { toFun := fun x => ⟨eU x.val, (hmem x.val).2 x.property⟩
      invFun := fun x => ⟨eU.symm x.val, (hmem (eU.symm x.val)).1 (by
        rw [eU.apply_symm_apply]
        exact x.property)⟩
      left_inv := fun x => Subtype.ext (eU.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (eU.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (eU.map_mul x.val y.val) }
  exact eP.trans ((principalUnits K n).equivMapOfInjective
    (integerUnitsToFieldUnits K) (integerUnitsToFieldUnits_injective K))

/-- The principal-unit equivalence preserves field values. -/
@[simp]
theorem localIntegerValuationPrincipalUnitsEquiv_apply_coe (n : ℕ)
    (x : higherPrincipalUnitGroup
      (completeDVFOfWithZeroValuation (localIntegerValuation K)) n) :
    ((localIntegerValuationPrincipalUnitsEquiv K n x).val : K) = (x.val.val : K) :=
  rfl

/-- The inverse principal-unit equivalence preserves field values. -/
@[simp]
theorem localIntegerValuationPrincipalUnitsEquiv_symm_apply_coe (n : ℕ)
    (x : fieldPrincipalUnits K n) :
    (((localIntegerValuationPrincipalUnitsEquiv K n).symm x).val.val : K) = (x.val : K) := by
  have h := congrArg (fun y : fieldPrincipalUnits K n => ((y : Kˣ) : K))
    ((localIntegerValuationPrincipalUnitsEquiv K n).apply_symm_apply x)
  simpa only [localIntegerValuationPrincipalUnitsEquiv_apply_coe] using h

end LocalFieldTheory
