/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFlag

/-! # Ordering the divisors of a regular local surface

A regular parameter gives a distinguished divisor. The other branches
are ordered by reverse inclusion of their intersection ideals with this
divisor. A function on a branch can be represented by a numerator and
denominator supported on earlier branches alone.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (f : ParameterFlag R)

/-- The ideal of intersection with the regular parameter divisor. -/
def intersection (p : HeightOnePrime R) : Ideal R := p.val.asIdeal ⊔ f.branch.val.asIdeal

/-- A branch whose functions have already been treated in the induction. -/
def Earlier (q p : HeightOnePrime R) : Prop :=
  q = f.branch ∨ intersection f p < intersection f q

theorem earlier_of_mem (p q : HeightOnePrime R) {x : R} (hx : x ∉ intersection f p)
    (hq : x ∈ q.val.asIdeal) : Earlier f q p := by
  let : IsDiscreteValuationRing (R ⧸ f.branch.val.asIdeal) := f.dvr
  let g := Ideal.Quotient.mk f.branch.val.asIdeal
  refine Or.inr (lt_of_le_not_ge (sup_le ?_ le_sup_right) ?_)
  · intro y hy
    obtain ⟨a, h | h⟩ := ValuationRing.cond (g x) (g y)
    · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h' : y - x * t ∈ f.branch.val.asIdeal :=
        Ideal.Quotient.eq.mp (h.symm.trans (map_mul _ _ _).symm)
      exact Submodule.mem_sup.mpr ⟨_, q.val.asIdeal.mul_mem_right t hq, _, h',
        add_sub_cancel _ _⟩
    · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h' : x - y * t ∈ f.branch.val.asIdeal :=
        Ideal.Quotient.eq.mp (h.symm.trans (map_mul _ _ _).symm)
      exact (hx (Submodule.mem_sup.mpr ⟨_, p.val.asIdeal.mul_mem_right t hy, _, h',
        add_sub_cancel _ _⟩)).elim
  · exact fun h => hx (h ((show q.val.asIdeal ≤ intersection f q from le_sup_left) hq))

variable [IsLocalRing R] (hdim : ringKrullDim R = 2) (p : HeightOnePrime R)
    (hp : p ≠ f.branch)

include hdim hp in
theorem exists_earlier_germ (x : R) (hx : x ∉ p.val.asIdeal) :
    ∃ (y : R) (hy : y ∉ p.val.asIdeal), germ p y hy = germ p x hx ∧
      ∀ q : HeightOnePrime R, y ∈ q.val.asIdeal → Earlier f q p := by
  suffices H : ∀ n : ℕ, ∀ (x : R) (hx : x ∉ p.val.asIdeal),
      branchOrder hdim p (germ p x hx) < (n : ℤ) →
      ∃ (y : R) (hy : y ∉ p.val.asIdeal), germ p y hy = germ p x hx ∧
        ∀ q : HeightOnePrime R, y ∈ q.val.asIdeal → Earlier f q p from
    H ((branchOrder hdim p (germ p x hx)).toNat + 1) x hx (by omega)
  intro n
  induction n with
  | zero =>
    intro a ha h
    exact (h.not_ge (branchOrder_germ_nonneg p hdim a ha)).elim
  | succ n ih =>
    intro a ha h
    by_cases hmem : a ∈ intersection f p
    · obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hc
      have ht := (primeDivisor_ne_iff f.ht p).mp hp.symm
      have he : a - f.t * d ∈ p.val.asIdeal := by rw [← hbc, add_sub_cancel_right]; exact hb
      have htd : f.t * d ∉ p.val.asIdeal := fun e =>
        ha (by simpa only [sub_add_cancel] using p.val.asIdeal.add_mem he e)
      have hd : d ∉ p.val.asIdeal := fun e => htd (p.val.asIdeal.mul_mem_left _ e)
      have hg := (germ_congr p ha htd he).trans (germ_mul p ht hd htd)
      rw [hg, map_add] at h
      have ht' := branchOrder_germ_pos p hdim f.t ht f.ht.not_isUnit
      obtain ⟨y, hy, ey, hq⟩ := ih d hd (by omega)
      have hty := p.val.isPrime.mul_notMem ht hy
      refine ⟨f.t * y, hty, ?_, fun q hq' => ?_⟩
      · rw [germ_mul p ht hy hty, ey, hg]
      · rcases q.val.isPrime.mem_or_mem hq' with h | h
        · exact Or.inl ((primeDivisor_eq_iff f.ht q).mpr h).symm
        · exact hq q h
    exact ⟨a, ha, rfl, fun q => earlier_of_mem f p q hmem⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten
