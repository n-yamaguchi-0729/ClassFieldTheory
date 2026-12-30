/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.CycleMap

/-! # Orders of rational representatives of completed local symbols -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain ClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K] (I : Ideal (𝓞 K))
    (v : HeightOneSpectrum (𝓞 K))

/-- The comparison with rational representatives preserves the order,
even at primes dividing the modulus. -/
theorem localSymbol_order (b : (v.adicCompletion K)ˣ) (a : Kˣ)
    (h : localSymbol K I v b = QuotientGroup.mk a) :
    -WithZero.log (v.valuation K a.val) = (FiniteIdeleGroup.localOrder v b).toAdd := by
  let x := IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a)
  have he : localSymbol K I v (x / b) = 1 := by
    rw [map_div, h, div_eq_one]
    exact localSymbol_principal K I v a
  have hz := (FiniteIdeleGroup.localOrder_eq_zero_iff v (x / b)).mpr
    (rayLocalHigherUnitGroup_le_integralUnits v _
      ((localSymbol_eq_one_iff K I v _).mp he))
  rw [map_div, toAdd_div, sub_eq_zero] at hz
  rw [← hz, FiniteIdeleGroup.localOrder_apply]
  exact (congrArg (fun z => -WithZero.log z) (v.valuedAdicCompletion_eq_valuation' a.val)).symm

theorem exists_modulusDivisor_prime :
    ∃ a : Kˣ, -WithZero.log (v.valuation K a.val) = 1 ∧
      modulusDivisor K I (IdeleGroup.finitePrimeIdele v) =
        modulusPoint K I v (QuotientGroup.mk a) := by
  let b := FiniteIdeleGroup.chosenLocalOrderSection v 1
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (localSymbol K I v b)
  refine ⟨a, (localSymbol_order K I v b a ha.symm).trans
    (FiniteIdeleGroup.localOrder_chosenLocalOrderSection v 1), ?_⟩
  rw [IdeleGroup.finitePrimeIdele, modulusDivisor_finitePlace, ha]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
