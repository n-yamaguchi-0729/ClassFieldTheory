/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation

/-! # Lifting the Milnor relations by multiplicative approximation -/

public section

universe u

namespace AlgebraicGeometry.RingMilnor.DVR

open Function IsLocalRing

variable {R S F E : Type u} [CommRing R] [CommRing S] [Field F] [Field E]
    [Algebra R F] [Algebra S E] (g : F →+* E) (I : Ideal R) (J : Ideal S)

local notation "G" => Units.map g.toMonoidHom

theorem approx_mul {x y : Eˣ} {a b : Fˣ} (hx : Approx J g x a) (hy : Approx J g y b) :
    Approx J g (x * y) (a * b) := by
  unfold Approx
  rw [map_mul, mul_div_mul_comm]
  exact (principal E J).mul_mem hx hy

theorem approx_div {x : Eˣ} {a b : Fˣ} (ha : Approx J g x a) (hb : Approx J g x b) :
    G (a / b) ∈ principal E J := by
  rw [map_div, ← div_div_div_cancel_left (G b) (G a) x]
  exact (principal E J).div_mem hb ha

theorem approx_self (a : Fˣ) : Approx J g (G a) a := by
  unfold Approx
  rw [div_self']
  exact (principal E J).one_mem

variable [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S E]
    (hJ : J ≠ ⊤) (hex : ∀ x : Eˣ, ∃ a : Fˣ, Approx J g x a)

include hJ hex in
theorem exists_approx_pair (x y : Eˣ) (hxy : (x : E) + y = 1) :
    ∃ a b : Fˣ, Approx J g x a ∧ Approx J g y b ∧ (a : F) + b = 1 := by
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := ValuationRing.isInteger_or_isInteger S ((x : E) / y)
  · obtain ⟨a, ha⟩ := hex x
    obtain ⟨b, h, hb⟩ := exists_approx_complement J g hJ x y hxy s hs a ha
    exact ⟨a, b, ha, hb, h⟩
  · rw [inv_div] at hs
    obtain ⟨b, hb⟩ := hex y
    obtain ⟨a, h, ha⟩ := exists_approx_complement J g hJ y x
      ((add_comm _ _).trans hxy) s hs b hb
    exact ⟨a, b, ha, hb, (add_comm _ _).trans h⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
    (hI : I ≠ ⊤) (hc : ∀ a : Fˣ, Units.map g.toMonoidHom a ∈ principal E J →
      a ∈ principal F (maximalIdeal R * I))

local notation "q" => QuotientAddGroup.mk' (fractionCongruence F I _)

include hJ hex hI hc in
/-- Any sufficiently precise multiplicative approximation determines a
homomorphism on Milnor groups. The approximating function itself need
not be multiplicative. -/
theorem exists_approximateHom (n : ℕ) :
    ∃ m : K E n →+ (K F n ⧸ fractionCongruence F I n),
      ∀ (a : Fin n → Eˣ) (b : Fin n → Fˣ), (∀ i, Approx J g (a i) (b i)) →
        m (symbol a) = q (symbol b) := by
  have hpair := exists_approx_pair g J hJ hex
  choose l hl using hex
  let L := fun a : Fin n → Eˣ => q (symbol (l ∘ a))
  have heq (a : Fin n → Eˣ) (b : Fin n → Fˣ)
      (h : ∀ i, Approx J g (a i) (b i)) : L a = q (symbol b) :=
    quotient_symbol_eq F I hI _ _ fun i => hc _ (approx_div g J (hl _) (h i))
  have hmul (a : Fin n → Eˣ) (i : Fin n) (x y : Eˣ) :
      L (update a i (x * y)) = L (update a i x) + L (update a i y) := by
    rw [heq (update a i (x * y)) (update (l ∘ a) i (l x * l y)) (by
      intro j
      by_cases e : j = i
      · subst j
        rw [update_self, update_self]
        exact approx_mul g J (hl x) (hl y)
      rw [update_of_ne e, update_of_ne e]
      exact hl (a j))]
    unfold L
    rw [symbol_mul, map_add, comp_update, comp_update]
  have hstein (a : Fin n → Eˣ) (i j : Fin n) (hij : i ≠ j)
      (h : (a i : E) + a j = 1) : L a = 0 := by
    obtain ⟨b, c, hb, hc', he⟩ := hpair _ _ h
    rw [heq a (update (update (l ∘ a) i b) j c) (by
      intro k
      by_cases hj : k = j
      · subst k
        rwa [update_self]
      rw [update_of_ne hj]
      by_cases hi : k = i
      · subst k
        rwa [update_self]
      rw [update_of_ne hi]
      exact hl (a k))]
    rw [symbol_steinberg (update (update (l ∘ a) i b) j c) i j hij
      (by rwa [update_of_ne hij, update_self, update_self]),
      map_zero]
  refine ⟨descend L hmul hstein (fun _ he => (zero_ne_one he).elim), ?_⟩
  intro a b h
  rw [descend_symbol, heq a b h]

end AlgebraicGeometry.RingMilnor.DVR
