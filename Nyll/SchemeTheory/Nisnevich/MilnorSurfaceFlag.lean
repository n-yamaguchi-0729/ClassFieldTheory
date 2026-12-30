/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceRelations
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE

/-! # A regular parameter flag and the split cycle map

Take a parameter cutting out a regular divisor and lift a uniformizer
of its local ring. The corresponding single summand maps to one.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

/-- A prime parameter whose quotient is a discrete valuation ring, and
a second parameter inducing a uniformizer in this quotient. -/
structure ParameterFlag (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] where
  /-- First parameter. -/
  t : R
  /-- The first parameter generates a prime ideal. -/
  ht : Prime t
  /-- The divisor is regular. -/
  dvr : IsDiscreteValuationRing (R ⧸ (primeDivisor ht).val.asIdeal)
  /-- Second parameter. -/
  s : R
  /-- Its restriction to the divisor is a uniformizer. -/
  hs : Irreducible (Ideal.Quotient.mk (primeDivisor ht).val.asIdeal s)

namespace ParameterFlag

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (f : ParameterFlag R)

/-- The regular divisor of the flag. -/
abbrev branch : HeightOnePrime R := primeDivisor f.ht

theorem s_notMem : f.s ∉ f.branch.val.asIdeal :=
  Ideal.Quotient.eq_zero_iff_mem.not.mp f.hs.ne_zero

/-- The function supported on the regular divisor given by the second parameter. -/
def generator : Residues R := component f.branch f.s f.s_notMem

/-- The section taking one to the class of the second parameter. -/
def splitting : ℤ →+ Residues R := zmultiplesHom _ f.generator

variable (hdim : ringKrullDim R = 2)

@[simp]
theorem cycle_generator : cycle hdim f.generator = 1 := by
  let : IsDiscreteValuationRing (R ⧸ f.branch.val.asIdeal) := f.dvr
  rw [generator, cycle_component, branchOrder_germ, Ring.ord_of_irreducible f.hs]
  rfl

@[simp]
theorem cycle_splitting (n : ℤ) : cycle hdim (f.splitting n) = n := by
  rw [splitting, zmultiplesHom_apply, map_zsmul, f.cycle_generator, zsmul_eq_mul,
    Int.cast_id, mul_one]

theorem cycle_comp_splitting : (cycle hdim).comp f.splitting = AddMonoidHom.id ℤ :=
  AddMonoidHom.ext (f.cycle_splitting hdim)

end ParameterFlag

section Regular

attribute [local instance] IsRegularLocalRing.isDomain

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)

include hdim in
/-- Every regular local surface admits such a flag. -/
theorem nonempty_parameterFlag : Nonempty (ParameterFlag R) := by
  have hlt := maximalIdeal_sq_lt_of_ringKrullDim_ne_zero (R := R)
    (hdim.trans_ne (by decide))
  obtain ⟨t, hmem, hsq⟩ : ∃ t : R, t ∈ maximalIdeal R ∧ t ∉ maximalIdeal R ^ 2 := by
    by_contra! h
    exact hlt.not_ge h
  have ht0 : t ≠ 0 := fun h => hsq (h.symm ▸ Ideal.zero_mem _)
  obtain ⟨hreg, hdim'⟩ := quotient_isRegularLocalRing R t hmem hsq
  have h1 : ringKrullDim (R ⧸ Ideal.span {t}) = 1 :=
    ENat.WithBot.add_one_cancel.mp ((hdim'.trans hdim).trans one_add_one_eq_two.symm)
  obtain ⟨hd, hv⟩ := ((isDiscreteValuationRing_tfae (R ⧸ Ideal.span {t})).out 3 1).mp
    (And.intro hreg h1)
  have ht : Prime t := (Ideal.span_singleton_prime ht0).mp
    ((Ideal.Quotient.isDomain_iff_prime (I := Ideal.span {t})).mp hd)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R ⧸ Ideal.span {t})
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective π
  exact ⟨⟨t, ht, hv, s, hs.symm ▸ hπ⟩⟩

/-- A chosen splitting based on a regular parameter flag. -/
def cycleSection : ℤ →+ Residues R := (nonempty_parameterFlag hdim).some.splitting

@[simp]
theorem cycle_cycleSection (n : ℤ) : cycle hdim (cycleSection hdim n) = n :=
  (nonempty_parameterFlag hdim).some.cycle_splitting hdim n

theorem cycle_surjective : Function.Surjective (cycle hdim) :=
  fun n => ⟨cycleSection hdim n, cycle_cycleSection hdim n⟩

end Regular

end AlgebraicGeometry.RingMilnor.Surface
