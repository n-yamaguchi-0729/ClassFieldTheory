/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Divisors

/-! # Missing finite places of an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

open Filter
open scoped RestrictedProduct

/-- The missing finite completions retain their usual topologies. -/
abbrev Boundary := ∀ v : {v : V // v ∉ U}, (v.val.adicCompletion K)ˣ

/-- Evaluation on the missing finite places. -/
def boundary : FiniteIdeleGroup K →ₜ* Boundary K U where
  toFun a v := a v.val
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun v => RestrictedProduct.continuous_eval v.val

open scoped Classical in
/-- Extend by one at all interior places before taking the restricted product. -/
def boundaryVector (x : Boundary K U) :
    Πʳ v : V, [(v.adicCompletion K)ˣ, (v.adicCompletionIntegers K).units]_[𝓟 U] :=
  RestrictedProduct.mk (fun v => if h : v ∉ U then x ⟨v, h⟩ else 1)
    (eventually_principal.mpr fun v hv => by
      rw [dite_eq_right (not_not.mpr hv)]
      exact Subgroup.one_mem _)

/-- The idèle that is one on every interior finite place. -/
def boundarySection (hU : Uᶜ.Finite) (x : Boundary K U) : FiniteIdeleGroup K :=
  RestrictedProduct.inclusion _ _ (le_principal_iff.mpr hU) (boundaryVector K U x)

theorem continuous_boundarySection (hU : Uᶜ.Finite) : Continuous (boundarySection K U hU) := by
  classical
  apply (RestrictedProduct.continuous_inclusion (le_principal_iff.mpr
    (show U ∈ cofinite from hU))).comp
  apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
  intro v
  by_cases h : v ∉ U
  · simp only [Function.comp_def, boundaryVector, RestrictedProduct.mk_apply, dite_eq_left h]
    exact continuous_apply (⟨v, h⟩ : {v : V // v ∉ U})
  · simp only [Function.comp_def, boundaryVector, RestrictedProduct.mk_apply, dite_eq_right h]
    exact continuous_const

@[simp]
theorem boundary_boundarySection (hU : Uᶜ.Finite) (x : Boundary K U) :
    boundary K U (boundarySection K U hU x) = x := by
  classical
  funext v
  change (boundaryVector K U x) v.val = x v
  simp only [boundaryVector, RestrictedProduct.mk_apply, dite_eq_left v.property]

theorem boundarySection_apply_of_mem (hU : Uᶜ.Finite) (x : Boundary K U) (v : V) (hv : v ∈ U) :
    boundarySection K U hU x v = 1 := by
  classical
  change (boundaryVector K U x) v = 1
  simp only [boundaryVector, RestrictedProduct.mk_apply, dite_eq_right (not_not.mpr hv)]

@[simp]
theorem divisor_boundarySection (hU : Uᶜ.Finite) (x : Boundary K U) :
    divisor K U (boundarySection K U hU x) = 1 := by
  apply (divisor_eq_one_iff K U _).mpr
  intro v hv
  rw [boundarySection_apply_of_mem K U hU x v hv]
  exact Subgroup.one_mem _

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
