/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDescent

/-! # Generation modulo the Milnor residues

A homomorphism on the divisor summands which kills residues is
determined by its value on a single flag. For a reducible equation
both factors have strictly smaller intersection multiplicity. For a
prime equation use the descent on the regular quotient.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.ParameterFlag

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] (f : ParameterFlag R) (hdim : ringKrullDim R = 2)
    {A : Type v} [AddCommGroup A] (φ : Residues R →+ A)
    (hφ : φ.comp (residues R) = 0) (hf : φ f.generator = 0)

include hφ hf hdim

theorem component_zero_of_lt (n : ℕ) (p : HeightOnePrime R) (x : R)
    (hx : x ∉ p.val.asIdeal) (hlt : cycle hdim (component p x hx) < (n : ℤ)) :
    φ (component p x hx) = 0 := by
  induction n generalizing p x with
  | zero =>
    rw [cycle_component, Nat.cast_zero] at hlt
    exact (hlt.not_ge (branchOrder_germ_nonneg p hdim x hx)).elim
  | succ n ih =>
    have step (q : HeightOnePrime R) (b : R) (hb : b ∉ q.val.asIdeal)
        (hle : cycle hdim (component q b hb) < cycle hdim (component p x hx)) :
        φ (component q b hb) = 0 :=
      ih q b hb (by omega)
    by_cases hu : IsUnit x
    · exact component_unit φ hφ p hu hx
    by_cases hp : Irreducible x
    · obtain ⟨a, ha, rfl⟩ := exists_primeDivisor p
      obtain ⟨q, b, hb, he, hle⟩ := f.descent_of_primes hdim φ hφ hf ha hp.prime hx
      exact he.trans (step q b hb hle)
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, x = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
      by_contra h
      apply hp
      exact ⟨hu, fun a b he =>
        or_iff_not_imp_left.mpr fun ha => of_not_not fun hb => h ⟨a, b, he, ha, hb⟩⟩
    obtain ⟨hma, hmb⟩ := notMem_factors p hx
    have he := component_mul p hma hmb hx
    have hva := step p a hma (by
      rw [he, map_add, lt_add_iff_pos_right, cycle_component]
      exact branchOrder_germ_pos p hdim b hmb hb)
    have hvb := step p b hmb (by
      rw [he, map_add, lt_add_iff_pos_left, cycle_component]
      exact branchOrder_germ_pos p hdim a hma ha)
    rw [he, map_add, hva, hvb, zero_add]

theorem component_zero (p : HeightOnePrime R) (x : R) (hx : x ∉ p.val.asIdeal) :
    φ (component p x hx) = 0 :=
  f.component_zero_of_lt hdim φ hφ hf ((cycle hdim (component p x hx)).toNat + 1)
    p x hx (by omega)

theorem single_zero (p : HeightOnePrime R) (z : Additive (Kappa p)ˣ) :
    φ (single p z) = 0 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_germ_sub p z
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr ((f.component_zero hdim φ hφ hf p x hx).trans
    (f.component_zero hdim φ hφ hf p y hy).symm)

/-- Killing the Milnor residues and a single regular flag forces a
homomorphism on the full direct sum to vanish. -/
theorem hom_eq_zero : φ = 0 := by
  classical
  apply AddMonoidHom.ext
  intro z
  change φ z = 0
  induction z using DFinsupp.induction with
  | h0 => exact map_zero _
  | ha p x z _ _ ih =>
    change φ (single p x + z) = 0
    rw [map_add, f.single_zero hdim φ hφ hf, ih, zero_add]

end AlgebraicGeometry.RingMilnor.Surface.ParameterFlag
