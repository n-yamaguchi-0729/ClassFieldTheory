/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceGermFamily

/-! # Approximating rational functions from the base of a pointed chart

Choose simultaneous numerators and denominators upstairs. Since the
congruence on each branch is determined near either of these elements
by a finite jet, both choices can be made in the base. -/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing B] (f : A →+* B) [IsLocalHom f]
    (hm : (maximalIdeal A).map f = maximalIdeal B)
    (hs : Function.Surjective (ResidueField.map f))
    (hdim : ringKrullDim B = 2) (J : Ideal B) {ι : Type v} [Finite ι]
    (q : ι → HeightOnePrime B) (hJ : ∀ i, ¬ J ≤ (q i).val.asIdeal)

include hm hs hdim hJ

theorem exists_pointed_germ (x : B) (hx : ∀ i, x ∉ (q i).val.asIdeal) :
    ∃ a : A, ∀ i, ∃ ha : f a ∉ (q i).val.asIdeal,
      germ (q i) (f a) ha - germ (q i) x (hx i) ∈ branchPrincipal J (q i) := by
  let := Fintype.ofFinite ι
  choose n hn using fun i => exists_germ_precision J (q i) hdim (hJ i) x (hx i)
  obtain ⟨a, ha⟩ := exists_pointed_approximation f hs hm (Finset.univ.sup n) x
  exact ⟨a, fun i => hn i (f a) (Ideal.pow_le_pow_right
    (Finset.le_sup (f := n) (Finset.mem_univ i)) ha)⟩

theorem exists_pointed_fractions (hq : Function.Injective q)
    (z : ∀ i, Additive (Kappa (q i))ˣ) :
    ∃ a b : A, ∀ i, ∃ (ha : f a ∉ (q i).val.asIdeal) (hb : f b ∉ (q i).val.asIdeal),
      germ (q i) (f a) ha - germ (q i) (f b) hb - z i ∈ branchPrincipal J (q i) := by
  obtain ⟨x, y, he⟩ := exists_simultaneous_germs q hq z
  choose hx hy e using he
  obtain ⟨a, ha⟩ := exists_pointed_germ f hm hs hdim J q hJ x hx
  obtain ⟨b, hb⟩ := exists_pointed_germ f hm hs hdim J q hJ y hy
  refine ⟨a, b, fun i => ?_⟩
  obtain ⟨ha, hax⟩ := ha i
  obtain ⟨hb, hby⟩ := hb i
  refine ⟨ha, hb, ?_⟩
  rw [← e, sub_sub_sub_comm]
  exact (branchPrincipal J (q i)).sub_mem hax hby

end AlgebraicGeometry.RingMilnor.Surface
