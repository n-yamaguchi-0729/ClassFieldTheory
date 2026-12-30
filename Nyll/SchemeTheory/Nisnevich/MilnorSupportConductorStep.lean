/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorSymbol

/-! # A conductor estimate for symbols with one given denominator

Let `c S ⊆ I`. If the level `δ` gives the congruence assertion in degree
`n+1`, the level `c² π δ` works one degree higher with second entry
`c y` for any divisor `y` of `π`. The first factor of `c` clears `y` and
the second clears the coefficient in the Steinberg relation.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR

variable {R S : Type u} [CommRing R] [CommRing S] (F : Type u) [Field F]
    [Algebra R F] [Algebra S F] (I : Ideal R) {n : ℕ} {δ : S}

local notation "U" => unitInField R F
local notation "V" => unitInField S F

/-- The level `δ` suffices for all symbols in degree `n+1` with arbitrary
tail and first entry a unit congruent to one modulo `δ`. -/
def SymbolControl (n : ℕ) (δ : S) : Prop :=
  ∀ (x : Sˣ), δ ∣ (x : S) - 1 → ∀ a : Fin n → Fˣ,
    prepend (unitInField S F x) (symbol a) ∈ fractionCongruence F I (n + 1)

variable [IsLocalRing R] [Algebra R S] [IsScalarTower R S F]
    (hI : I ≠ ⊤) {c : R} (hc : CarriesInto S I c)

local notation "f" => algebraMap R S

omit [IsLocalRing R] in
theorem unit_tower (u : Rˣ) :
    V (Units.map (algebraMap R S).toMonoidHom u) = U u :=
  Units.ext (IsScalarTower.algebraMap_apply R S F (u : R)).symm

include hI hc in
theorem symbolControl_zero : SymbolControl F I 0 (f c) := by
  intro x hx a
  obtain ⟨z, hz⟩ := hx
  obtain ⟨r, hr, he⟩ := hc z
  let u := (unit_one_sub I hI (-r) (I.neg_mem hr)).unit
  have hu : (u : R) = 1 + r := sub_neg_eq_add _ _
  have hu' : (u : R) - 1 ∈ I := by rwa [hu, add_sub_cancel_left]
  have hx' : Units.map (algebraMap R S).toMonoidHom u = x := by
    apply Units.ext
    change f (u : R) = (x : S)
    rw [hu, map_add, map_one, he, ← hz, add_sub_cancel]
  let b : Fin 0 → Rˣ := fun i => Fin.elim0 i
  rw [← hx', unit_tower, show a = U ∘ b from funext fun i => Fin.elim0 i, prepend_unit_symbol]
  exact ⟨symbol (Fin.cons u b), symbol_mem_congruence _ _ 0 (by rwa [Fin.cons_zero]),
    map_symbol _ _⟩

include hI hc in
theorem prepend_conductor_divisor (h : SymbolControl F I n δ) (π : S)
    (x : Sˣ) (hx : f c ^ 2 * π * δ ∣ (x : S) - 1)
    (y : S) (hy : y ∣ π) (t : Fˣ) (ht : (t : F) = algebraMap S F (f c * y))
    (a : Fin n → Fˣ) :
    prepend (V x) (prepend t (symbol a)) ∈ fractionCongruence F I (n + 2) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨p, hp⟩ := hy
  obtain ⟨r, hr, hfr⟩ := hc y
  obtain ⟨s, hs, hfs⟩ := hc (p * δ * -z)
  have htt : (t : F) = algebraMap R F r := by
    rw [IsScalarTower.algebraMap_apply R S F r, hfr, ht]
  have e : 1 - (x : S) = f (r * s) := by
    rw [← neg_sub, hz, hp, map_mul, hfr, hfs]
    ring
  have hx' : 1 - (V x : F) = algebraMap R F (r * s) := by
    change 1 - algebraMap S F (x : S) = _
    rw [IsScalarTower.algebraMap_apply R S F (r * s), ← e, map_sub, map_one]
  apply prepend_factor_mem I hI _ _ r s hr hs htt hx'
  intro u hu
  rw [← unit_tower (R := R) (S := S) F u]
  apply h _ _ a
  change δ ∣ f (u : R) - 1
  rw [← map_one (f), ← map_sub, hu, map_mul, hfs]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _

end Modification

end AlgebraicGeometry.RingMilnor
