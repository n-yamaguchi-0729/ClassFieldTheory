/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFlagRelations

/-! # Descent on local intersection multiplicity

Compare the two prime elements modulo the first parameter. Divisibility
is total in that quotient. After exchanging the elements if necessary,
write the second as a multiple of the first plus a multiple of the
parameter. The latter factorization decreases the intersection number.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] {x y : R}

/-- A nonzero product on a divisor has two nonzero factors there. -/
theorem notMem_factors (p : HeightOnePrime R) (h : x * y ∉ p.val.asIdeal) :
    x ∉ p.val.asIdeal ∧ y ∉ p.val.asIdeal :=
  ⟨fun hx => h (Ideal.mul_mem_right _ _ hx), fun hy => h (Ideal.mul_mem_left _ _ hy)⟩

namespace ParameterFlag

variable [IsDomain R] [IsNoetherianRing R] (f : ParameterFlag R)

/-- Divide in the regular quotient, then restrict to the divisor of the first argument. -/
theorem component_of_divides (hx : Prime x) (hm : y ∉ (primeDivisor hx).val.asIdeal)
    (hd : Ideal.Quotient.mk f.branch.val.asIdeal x ∣ Ideal.Quotient.mk f.branch.val.asIdeal y) :
    ∃ (b : R) (ht : f.t ∉ (primeDivisor hx).val.asIdeal)
      (hb : b ∉ (primeDivisor hx).val.asIdeal),
      component (primeDivisor hx) y hm =
        component (primeDivisor hx) f.t ht + component (primeDivisor hx) b hb := by
  obtain ⟨a', ha⟩ := hd
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  have h : y - x * a ∈ Ideal.span {f.t} :=
    Ideal.Quotient.eq.mp (ha.trans (map_mul _ _ _).symm)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
  have he : y - f.t * b ∈ (primeDivisor hx).val.asIdeal := by
    rw [← hb, sub_sub_cancel]
    exact Ideal.mul_mem_right _ _ (primeDivisor_mem hx)
  have hn : f.t * b ∉ (primeDivisor hx).val.asIdeal := by
    intro hn
    exact hm (by simpa only [sub_add_cancel] using Ideal.add_mem _ he hn)
  obtain ⟨ht, hb'⟩ := notMem_factors _ hn
  exact ⟨b, ht, hb', (component_congr _ hm hn he).trans (component_mul _ ht hb' hn)⟩

variable [IsLocalRing R] [UniqueFactorizationMonoid R] (hdim : ringKrullDim R = 2)
    {A : Type v} [AddCommGroup A] (φ : Residues R →+ A)
    (hφ : φ.comp (residues R) = 0) (hf : φ f.generator = 0)

include hφ hf

theorem descent_of_divides (hx : Prime x) (hm : y ∉ (primeDivisor hx).val.asIdeal)
    (hd : Ideal.Quotient.mk f.branch.val.asIdeal x ∣ Ideal.Quotient.mk f.branch.val.asIdeal y) :
    ∃ (b : R) (hb : b ∉ (primeDivisor hx).val.asIdeal),
      φ (component (primeDivisor hx) y hm) = φ (component (primeDivisor hx) b hb) ∧
      cycle hdim (component (primeDivisor hx) b hb) <
        cycle hdim (component (primeDivisor hx) y hm) := by
  obtain ⟨b, ht, hb, he⟩ := f.component_of_divides hx hm hd
  refine ⟨b, hb, ?_, ?_⟩
  · rw [he, map_add, f.component_parameter_zero φ hφ hf, zero_add]
  · rw [he, map_add, lt_add_iff_pos_left, cycle_component]
    exact branchOrder_germ_pos _ hdim _ ht f.ht.not_isUnit

/-- For two distinct prime divisors the class can always be moved to
one of strictly smaller multiplicity. The argument uses no assumption
on the size of the residue field. -/
theorem descent_of_primes (hx : Prime x) (hy : Prime y)
    (hm : y ∉ (primeDivisor hx).val.asIdeal) :
    ∃ (q : HeightOnePrime R) (b : R) (hb : b ∉ q.val.asIdeal),
      φ (component (primeDivisor hx) y hm) = φ (component q b hb) ∧
      cycle hdim (component q b hb) < cycle hdim (component (primeDivisor hx) y hm) := by
  let : IsDiscreteValuationRing (R ⧸ f.branch.val.asIdeal) := f.dvr
  obtain ⟨a, h | h⟩ := ValuationRing.cond (Ideal.Quotient.mk f.branch.val.asIdeal x)
    (Ideal.Quotient.mk f.branch.val.asIdeal y)
  · exact ⟨primeDivisor hx, f.descent_of_divides hdim φ hφ hf hx hm ⟨a, h.symm⟩⟩
  · have hn : x ∉ (primeDivisor hy).val.asIdeal :=
      (primeDivisor_ne_iff hx _).mp ((primeDivisor_ne_iff hy _).mpr hm).symm
    rw [component_symm φ hφ hx hy hm hn,
      component_symm (cycle hdim) (cycle_comp_residues hdim) hx hy hm hn]
    exact ⟨primeDivisor hy, f.descent_of_divides hdim φ hφ hf hy hn ⟨a, h.symm⟩⟩

end ParameterFlag

end AlgebraicGeometry.RingMilnor.Surface
