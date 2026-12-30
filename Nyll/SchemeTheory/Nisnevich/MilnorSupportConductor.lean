/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDepth
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Finiteness.Basic

/-! # A conductor contained in a prescribed nonzero ideal

For a finite birational inclusion of domains `R ⊂ S` and a nonzero
ideal `I ⊆ R`, a single nonzero element of `R` carries all of `S` into
`I`. No normality or dimension assumption is needed here.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

variable {R : Type u} [CommRing R] [IsDomain R] (S : Type u) [CommRing S]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra S F] [IsFractionRing S F] [Algebra R S] [IsScalarTower R S F]

/-- A conductor element taking the entire finite modification into `I`. -/
def CarriesInto (I : Ideal R) (c : R) : Prop :=
  ∀ b : S, ∃ r ∈ I, algebraMap R S r = algebraMap R S c * b

include F in
theorem exists_conductor_inside [Module.Finite R S] (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ c : R, c ≠ 0 ∧ CarriesInto S I c := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  let i := IsScalarTower.toAlgHom R S F
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s i
  have hm (b : S) : (d : R) • b ∈ LinearMap.range (Algebra.linearMap R S) := by
    have h : b ∈ Submodule.span R (s : Set S) := hs.symm ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, ha⟩ := hd u hu
      refine ⟨a, IsFractionRing.injective S F ?_⟩
      change i (algebraMap R S a) = i ((d : R) • u)
      rw [map_smul, i.commutes]
      exact ha
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ e₁ e₂ => rw [smul_add]; exact add_mem e₁ e₂
    | smul c z _ h => rw [smul_comm]; exact Submodule.smul_mem _ c h
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨a * d, mul_ne_zero hne (nonZeroDivisors.ne_zero d.property), fun b => ?_⟩
  obtain ⟨z, hz⟩ := hm b
  refine ⟨a * z, I.mul_mem_right z ha, ?_⟩
  change algebraMap R S z = (d : R) • b at hz
  rw [map_mul, map_mul, hz, Algebra.smul_def, mul_assoc]

end Modification

end AlgebraicGeometry.RingMilnor
