/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruence
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Reduction of Milnor K-groups of local rings

Units lift modulo a proper ideal of a local ring. To lift a Steinberg
relation, lift its first entry and use the complementary element as
the second entry. The resulting symbol modulo the congruence subgroup
is independent of all the lifts. -/

public section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function

variable {R S : Type u} [CommRing R] [CommRing S]

/-- A homomorphism surjective on units is surjective on every Milnor group. -/
theorem map_surjective_of_units (f : R →+* S)
    (h : Surjective (Units.map f.toMonoidHom)) (n : ℕ) : Surjective (map f n) := by
  have he : QuotientAddGroup.mk' (map f n).range = 0 := by
    apply hom_ext
    intro a
    choose b hb using fun i => h (a i)
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨symbol b, ?_⟩
    rw [map_symbol, show Units.map f.toMonoidHom ∘ b = a from funext hb]
  intro x
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he x)

/-- Surjective local homomorphisms induce surjections on all Milnor groups. -/
theorem map_surjective_of_localHom (f : R →+* S) [IsLocalHom f] (hf : Surjective f) (n : ℕ) :
    Surjective (map f n) :=
  map_surjective_of_units f (IsLocalRing.surjective_units_map_of_local_ringHom f hf
    inferInstance) n

variable (I : Ideal R) (n : ℕ)

local notation "π" => Ideal.Quotient.mk I
local notation "ρ" => Units.map (RingHom.toMonoidHom (Ideal.Quotient.mk I))
local notation "q" => QuotientAddGroup.mk' (congruence I n)

/-- A section on units supplies the inverse to reduction modulo the
congruence subgroup, even if that section is not multiplicative. -/
private theorem exists_lift_quotient [Nontrivial (R ⧸ I)] [IsLocalHom (Ideal.Quotient.mk I)] :
    ∃ g : K (R ⧸ I) n →+ K R n ⧸ congruence I n, g.comp (map (π) n) = q := by
  obtain ⟨s, hs⟩ := (IsLocalRing.surjective_units_map_of_local_ringHom (π)
    Ideal.Quotient.mk_surjective inferInstance).hasRightInverse
  have hs' (a : Fin n → (R ⧸ I)ˣ) : ρ ∘ (s ∘ a) = a := funext fun i => hs (a i)
  let g := fun a : Fin n → (R ⧸ I)ˣ => q (symbol (s ∘ a))
  have hm : ∀ a i x y, g (update a i (x * y)) = g (update a i x) + g (update a i y) := by
    intro a i x y
    refine (congruence_symbol_eq I _ (update (s ∘ a) i (s x * s y)) ?_).trans ?_
    · rw [hs', comp_update, hs', map_mul, hs x, hs y]
    rw [symbol_mul, map_add]
    unfold g
    rw [comp_update, comp_update]
  have ht : ∀ a i j, i ≠ j → (a i : R ⧸ I) + (a j : R ⧸ I) = 1 → g a = 0 := by
    intro a i j hij ha
    let y := 1 - (s (a i) : R)
    have hy : π y = a j := by
      unfold y
      rw [map_sub, map_one, show π (s (a i)) = a i from congrArg Units.val (hs _)]
      exact (eq_sub_of_add_eq' ha).symm
    have u : IsUnit y := isUnit_of_map_unit (π) y (by rw [hy]; exact (a j).isUnit)
    have hu : ρ u.unit = a j := Units.ext hy
    refine (congruence_symbol_eq I _ (update (s ∘ a) j u.unit) ?_).trans ?_
    · rw [hs', comp_update, hs', hu, update_eq_self]
    rw [symbol_steinberg _ i j hij, map_zero]
    rw [update_of_ne hij, update_self]
    exact add_sub_cancel _ _
  refine ⟨descend g hm ht (fun _ h => (zero_ne_one h).elim), ?_⟩
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, map_symbol, descend_symbol]
  exact congruence_symbol_eq I _ a (hs' _)

/-- If the quotient map is local and the quotient is nonzero, its
induced kernel is exactly the subgroup of congruence symbols. -/
theorem ker_map_quotient_of_localHom [Nontrivial (R ⧸ I)]
    [IsLocalHom (Ideal.Quotient.mk I)] :
    (map (π) n).ker = congruence I n := by
  refine le_antisymm ?_ (congruence_le_ker I n)
  obtain ⟨g, hg⟩ := exists_lift_quotient I n
  intro x hx
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q x = 0
  rw [← hg, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hx, map_zero]

variable [IsLocalRing R]

/-- The kernel theorem for every proper ideal of a local ring, including
the degree-zero case. -/
theorem ker_map_quotient (hI : I ≠ ⊤) : (map (π) n).ker = congruence I n := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have := IsLocalHom.of_surjective (π) Ideal.Quotient.mk_surjective
  exact ker_map_quotient_of_localHom I n

/-- Reduction is surjective even for the unit ideal, where the target vanishes. -/
theorem map_quotient_surjective : Surjective (map (π) n) := by
  by_cases hI : I = ⊤
  · have : Subsingleton (R ⧸ I) := not_nontrivial_iff_subsingleton.mp
      (fun h => (Ideal.Quotient.nontrivial_iff.mp h) hI)
    have := subsingleton_of_subsingleton (R := R ⧸ I) n
    exact fun x => ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have := IsLocalHom.of_surjective (π) Ideal.Quotient.mk_surjective
  exact map_surjective_of_localHom (π) Ideal.Quotient.mk_surjective n

end AlgebraicGeometry.RingMilnor
