/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.BoundaryClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.CycleMap
public import Nyll.SchemeTheory.Cycles.Zero.IntegerPrincipal
public import Nyll.SchemeTheory.Cycles.Zero.DedekindOrder

/-! # Principal cycles on a number ring open and the idèle presentation -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]
    (hd : topologicalKrullDim X = 1)

local notation "U" => places K (Set.range j)
local notation "e" => dedekindFunctionFieldEquiv (CommRingCat.of (𝓞 K)) K j

/-- Comparison at each finite prime uses the length of the stalk
quotient on one side and the normalized completed valuation on the other. -/
theorem cycleEquiv_integerPrincipal (x : Kˣ) :
    (cycleEquiv K j (ZeroCycle.integerPrincipal p hd (e (x : K)))).toMul =
      interiorDivisor K U (IdeleGroup.principalIdele K x) := by
  have := p.arithmetic_locallyNoetherian
  apply (divisorEquiv K U).injective
  apply Multiplicative.toAdd.injective
  ext v
  change Finsupp.equivMapDomain (primeEquiv K j).symm
    (ZeroCycle.integerPrincipal p hd (e (x : K))) v =
    (divisorEquiv K U (divisor K U
      (IdeleGroup.finiteCoordinates (IdeleGroup.principalIdele K x)))).toAdd v
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, divisor_apply,
    FiniteIdeleGroup.localOrder_apply, ZeroCycle.integerPrincipal_apply]
  exact (ord_open_dedekind (.of (𝓞 K)) K j v.val _ (primePoint_image K j v) (x : K)).trans
    (congrArg (fun z => -WithZero.log z) (v.val.valuedAdicCompletion_eq_valuation' (x : K))).symm

include p hd in
/-- Killing all local factors outside the open imposes exactly the
principal divisor relations of the same number field. -/
theorem cycles_mem_boundaryClasses_iff (d : ZeroCycle X) :
    (cycles K j d).toMul ∈ boundaryClasses K U ↔
      ∃ f : X.functionField, f ≠ 0 ∧ d = ZeroCycle.integerPrincipal p hd f := by
  change divisorClass K U (finite_missing_places K j) (cycleEquiv K j d).toMul ∈ _ ↔ _
  rw [divisorClass_mem_boundaryClasses_iff]
  constructor
  · rintro ⟨x, h⟩
    refine ⟨e (x : K), (map_ne_zero_iff _ (e).injective).mpr x.ne_zero, ?_⟩
    apply (cycleEquiv K j).injective
    exact Additive.toMul.injective (h.trans (cycleEquiv_integerPrincipal K j p hd x).symm)
  · rintro ⟨f, hf, rfl⟩
    let x := Units.mk0 ((e).symm f) ((map_ne_zero_iff _ (e).symm.injective).mpr hf)
    have he : e (x : K) = f := (e).apply_symm_apply _
    exact ⟨x, by rw [← he, cycleEquiv_integerPrincipal]⟩

theorem exists_cycle_mod_boundary (b : Classes K U) :
    ∃ d, b / (cycles K j d).toMul ∈ boundaryClasses K U := by
  obtain ⟨v, hv⟩ := exists_divisor_mod_boundary K U (finite_missing_places K j) b
  obtain ⟨d, hd⟩ := (cycleEquiv K j).surjective (Additive.ofMul v)
  refine ⟨d, ?_⟩
  change b / divisorClass K U (finite_missing_places K j) (cycleEquiv K j d).toMul ∈ _
  rw [hd]
  exact hv

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
