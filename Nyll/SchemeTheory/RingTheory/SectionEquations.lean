/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.DedekindDenominator

/-! # Equations extending a section over a Dedekind domain

The selected coordinates are held constant at their values along the
section. Clearing all denominators gives a global ideal. Locally along
the section only one denominator per coordinate will be needed.
-/

@[expose] public section

universe u v w z

namespace Ideal

variable {S : Type u} [CommRing S] {T : Type v} [CommRing T]
    {E : Type w} [Field E] [Algebra S E] {R : Type z} [CommRing R]
    (i : S →+* T) (g : T →+* E) (f : R →+* T) (s : Set R)

/-- The equations obtained by fixing the coordinates in `s` to the
values specified by `g`, regarded as fractions of elements of `S`. -/
def sectionEquations : Ideal T :=
  span {z | ∃ x ∈ s, ∃ a b : S, g (f x) * algebraMap S E b = algebraMap S E a ∧
    z = f x * i b - i a}

theorem sectionEquations_le_iff (J : Ideal T) :
    sectionEquations i g f s ≤ J ↔
      ∀ x ∈ s, ∀ a b : S, g (f x) * algebraMap S E b = algebraMap S E a →
        f x * i b - i a ∈ J := by
  rw [sectionEquations, Ideal.span_le]
  exact ⟨fun h x hx a b he => h ⟨x, hx, a, b, he, rfl⟩, by
    rintro h _ ⟨x, hx, a, b, he, rfl⟩
    exact h x hx a b he⟩

variable (hi : ∀ a : S, g (i a) = algebraMap S E a)

include hi in
theorem sectionEquations_le_ker : sectionEquations i g f s ≤ RingHom.ker g := by
  rw [sectionEquations_le_iff]
  intro x _ a b e
  rw [RingHom.mem_ker, map_sub, map_mul, hi, hi, e, sub_self]

variable [IsDedekindDomain S] [IsFractionRing S E]

include hi in
/-- At a vertical prime meeting the section, the fixed coordinates
that vanish at the centre vanish on the whole vertical component. -/
theorem span_le_comap_of_sectionEquations (q m : Ideal T) [q.IsPrime] [m.IsPrime]
    (hv : q.comap i ≠ ⊥) (hq : q ≤ m) (hg : RingHom.ker g ≤ m)
    (hs : ∀ x ∈ s, f x ∈ m) (h : sectionEquations i g f s ≤ q) :
    span s ≤ q.comap f := by
  have hm := Ideal.isMaximal_of_isPrime_of_ne_bot (q.comap i) hv
  have he := hm.eq_of_le (show m.comap i ≠ ⊤ from Ideal.IsPrime.ne_top')
    (Ideal.comap_mono hq)
  apply Ideal.span_le.mpr
  intro x hx
  obtain ⟨b, hb, a, ha⟩ := exists_denominator_at_section i g hi m hg (f x)
  have hd := (sectionEquations_le_iff i g f s q).mp h x hx a b ha
  have hia : i a ∈ q := by
    change a ∈ q.comap i
    rw [he]
    change i a ∈ m
    exact (sub_sub_cancel (f x * i b) (i a)) ▸ m.sub_mem (m.mul_mem_right _ (hs x hx)) (hq hd)
  have hp : f x * i b ∈ q := (sub_add_cancel (f x * i b) (i a)) ▸ q.add_mem hd hia
  exact (Ideal.IsPrime.mem_or_mem inferInstance hp).resolve_right fun h' => hb (hq h')

end Ideal
