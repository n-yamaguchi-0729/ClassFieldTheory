/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Henselian
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.InfinitePlaces
import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete
import Nyll.ValuedFieldTheory.Valuation.Henselian.PrincipalUnitRoots
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Powers of algebraic local elements near the identity

The archimedean condition is positivity at the real places. At the
remaining boundary points use the open group of local powers. Algebraicity
of a nonzero power over the base field implies algebraicity of its root.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

open IdeleGroup RayClass
open scoped WithZero

variable (n : ℕ) (hn : 0 < n)

omit [NumberField K] in
include hn in
theorem pow_mem_henselianUnits_iff {F : Type*} [Field F] [Algebra K F] (a : Fˣ) :
    a ^ n ∈ henselianUnits K F ↔ a ∈ henselianUnits K F := by
  change IsAlgebraic K (↑(a ^ n) : F) ↔ IsAlgebraic K (a : F)
  rw [Units.val_pow_eq_pow_val, isAlgebraic_iff_isIntegral,
    isAlgebraic_iff_isIntegral, IsIntegral.pow_iff hn]

include hn in
theorem pow_mem_henselianIdeles_iff (a : I) :
    a ^ n ∈ henselianIdeles K U ↔ a ∈ henselianIdeles K U := by
  refine ⟨fun ha => ?_, fun ha => Subgroup.pow_mem _ ha _⟩
  obtain ⟨hi, hf⟩ := (mem_henselianIdeles K U _).mp ha
  apply (mem_henselianIdeles K U _).mpr
  constructor
  · intro w
    apply (pow_mem_henselianUnits_iff K n hn (infiniteComponent w a)).mp
    rw [← map_pow]
    exact hi w
  · intro v hv
    apply (pow_mem_henselianUnits_iff K n hn (finiteComponent v a)).mp
    rw [← map_pow]
    exact hf v hv

include hn in
theorem isOpen_adicPower (v : V) :
    IsOpen ((powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range :
      Set (v.adicCompletion K)ˣ) := by
  have := ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
    (K := v.adicCompletion K) (Gamma := ℤᵐ⁰)
  exact ValuationTheory.isOpen_unit_pow_range (Γ := ℤᵐ⁰) n
    (Nat.cast_ne_zero.mpr hn.ne')

/-- A subgroup of the local coordinates with zero divisor, an
archimedean positive tuple and finite boundary entries that are powers. -/
def powerCoordinates : Subgroup (Coordinates K U) :=
  narrowInfiniteCongruenceSubgroup.prod
    ((Subgroup.pi Set.univ fun v : {v : V // v ∉ U} =>
      (powMonoidHom n : (v.val.adicCompletion K)ˣ →* (v.val.adicCompletion K)ˣ).range).prod ⊥)

include hn in
theorem isOpen_powerCoordinates (hU : Uᶜ.Finite) :
    IsOpen (powerCoordinates K U n : Set (Coordinates K U)) := by
  have : Finite {v : V // v ∉ U} := hU
  unfold powerCoordinates
  rw [Subgroup.coe_prod, Subgroup.coe_prod, Subgroup.coe_pi]
  exact isOpen_narrowInfiniteCongruenceSubgroup.prod
    ((isOpen_set_pi Set.finite_univ fun v _ => isOpen_adicPower K n hn v.val).prod
      (isOpen_discrete _))

include hn in
/-- Locally at the identity we can take a root with *all* finite
coordinates algebraic, using one at each interior place. -/
theorem exists_henselianIdele_pow (hU : Uᶜ.Finite) (c : henselianCoordinates K U)
    (hc : c.val ∈ powerCoordinates K U n) :
    ∃ a : I, a ∈ henselianIdeles K ∅ ∧ (coordinates K U a) ^ n = c.val := by
  rw [powerCoordinates, Subgroup.mem_prod, Subgroup.mem_prod, Subgroup.mem_pi,
    Subgroup.mem_bot, mem_narrowInfiniteCongruenceSubgroup_iff] at hc
  obtain ⟨hi, hf, hd⟩ := hc
  choose b hb using fun w => exists_infinitePositiveSubgroup_nthRoot w n hn _ (hi w)
  choose t ht using fun v => hf v (Set.mem_univ v)
  let a : I := ofComponents (ContinuousMulEquiv.piUnits.symm b) (boundarySection K U hU t)
  have he : (coordinates K U a) ^ n = c.val := by
    rw [coordinates_apply]
    simp only [a, infinitePart_ofComponents, finiteCoordinates_ofComponents,
      boundary_boundarySection, divisor_boundarySection]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (ContinuousMulEquiv.piUnits.symm b) ^ n = _
      apply ContinuousMulEquiv.piUnits.injective
      rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
      exact funext hb
    · exact funext ht
    · exact (one_pow n).trans hd.symm
  have ha : a ∈ henselianIdeles K U := by
    apply (pow_mem_henselianIdeles_iff K U n hn a).mp
    change coordinates K U (a ^ n) ∈ henselianCoordinates K U
    rw [map_pow, he]
    exact c.property
  obtain ⟨ha₁, ha₂⟩ := (mem_henselianIdeles K U a).mp ha
  refine ⟨a, (mem_henselianIdeles K ∅ a).mpr ⟨ha₁, ?_⟩, he⟩
  intro v _
  by_cases hv : v ∈ U
  · rw [finiteComponent_apply]
    simp only [a, finiteCoordinates_ofComponents]
    rw [boundarySection_apply_of_mem K U hU t v hv]
    exact isAlgebraic_one
  exact ha₂ v hv

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
