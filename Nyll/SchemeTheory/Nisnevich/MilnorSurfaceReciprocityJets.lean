/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReciprocity

/-! # Finite jet dependence in a local unit

With the other entry fixed, the character of a pair depends only on
a finite jet of a unit. Only prime divisors of the fixed rational
function enter the estimate. -/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing IsDiscreteValuationRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R)

theorem germ_mem_branchPrincipal_of_mem_sup (p : HeightOnePrime R) (a : Rˣ)
    (ha : (a : R) - 1 ∈ p.val.asIdeal ⊔ J) :
    germ p a (Ideal.notMem_of_isUnit _ a.isUnit) ∈ branchPrincipal J p := by
  let π := Ideal.Quotient.mk p.val.asIdeal
  have h : (p.val.asIdeal ⊔ J).map π = J.map π := by
    rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker π).mpr
      (by rw [show π = Ideal.Quotient.mk p.val.asIdeal from rfl, Ideal.mk_ker]), bot_sup_eq]
  apply (DVR.mem_principal (Kappa p) (J.map π) _).mpr
  refine ⟨Units.map π.toMonoidHom a, ?_, rfl⟩
  change π (a : R) - 1 ∈ J.map π
  simpa only [h, map_sub, map_one] using Ideal.mem_map_of_mem π ha

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

attribute [local instance] dvr

local notation "F" => FractionRing R

/-- The primes where a fixed fraction is not a unit. -/
def nonUnitPrimes (u : Fˣ) : Set (HeightOnePrime R) :=
  {p | ¬ ∃ a : (At p)ˣ, DVR.unitInField (At p) F a = u}

omit [IsIntegrallyClosed R] in
theorem nonUnitPrimes_finite (u : Fˣ) : (nonUnitPrimes u).Finite :=
  eventually_unitInField u

theorem residueAt_fieldPair_of_unit (p : HeightOnePrime R) {u : Fˣ}
    (hu : p ∉ nonUnitPrimes u) (x : Rˣ) :
    residueAt p (fieldPair u (fractionUnit x.ne_zero)) = 0 := by
  obtain ⟨a, rfl⟩ := not_not.mp hu
  obtain ⟨π, hπ⟩ := exists_irreducible (At p)
  rw [residueAt_fieldPair_unit p hπ, DVR.ord_unit, zero_smul]

variable [IsLocalRing R] (hdim : ringKrullDim R = 2)

omit [IsIntegrallyClosed R] [IsDomain R] in
include hdim in
theorem exists_uniform_branch_jet (s : Set (InteriorPrime J)) (hs : s.Finite) :
    ∃ n : ℕ, ∀ p ∈ s, maximalIdeal R ^ n ≤ p.val.val.asIdeal ⊔ J := by
  let := hs.fintype
  choose n hn using fun p : s => exists_pow_le_branch_sup J p.val.val hdim p.val.property
  refine ⟨Finset.univ.sup n, fun p hp => ?_⟩
  exact (Ideal.pow_le_pow_right (Finset.le_sup (f := n) (Finset.mem_univ ⟨p, hp⟩))).trans
    (hn ⟨p, hp⟩)

variable {A : Type v} [AddCommGroup A]
    (χ : ∀ p : InteriorPrime J, Additive (Kappa p.val)ˣ →+ A)

include hdim in
theorem exists_localCharacter_jet (h : HasBranchModulus J χ) (u : Fˣ) :
    ∃ n : ℕ, ∀ x ∈ DVR.principal F (maximalIdeal R ^ n),
      localCharacter J χ (fieldPair u x) = 0 := by
  have hs : {p : InteriorPrime J | p.val ∈ nonUnitPrimes u}.Finite :=
    (nonUnitPrimes_finite u).preimage Subtype.val_injective.injOn
  obtain ⟨n, hn⟩ := exists_uniform_branch_jet J hdim _ hs
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨a, ha, he⟩ := (DVR.mem_principal F _ x).mp hx
  have e : fractionUnit a.ne_zero = x := Units.ext he
  rw [← e]
  apply branchEvaluation_eq_zero J χ h (restrictResidues J (residues R
    (fieldPair u (fractionUnit a.ne_zero))))
  intro p
  rw [restrictResidues_apply, residues_apply]
  by_cases hp : p.val ∈ nonUnitPrimes u
  · obtain ⟨π, hπ⟩ := exists_irreducible (At p.val)
    rw [residueAt_fieldPair_unit p.val hπ]
    exact (branchPrincipal J p.val).zsmul_mem
      (germ_mem_branchPrincipal_of_mem_sup J p.val a (hn p hp ha)) _
  · rw [residueAt_fieldPair_of_unit p.val hp]
    exact AddSubgroup.zero_mem _

end AlgebraicGeometry.RingMilnor.Surface
