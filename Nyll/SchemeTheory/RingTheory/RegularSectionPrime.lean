/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularSectionQuotient
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Recognizing the image of a curve under a finite morphism -/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] {n : ℕ} {I J P Q : Ideal R}

/-- A nonclosed point on a regular local curve is its generic point. -/
theorem RegularSection.eq_of_le_of_not_isMaximal (h : RegularSection Q 1)
    [P.IsPrime] (hP : ¬ P.IsMaximal) (i : Q ≤ P) : Q = P := by
  let f := Ideal.Quotient.mk Q
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have he : (P.map f).comap f = P := by
    rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_of_le_left i]
  have hb : P.map f = ⊥ := by
    by_contra hn
    have := h.1
    have : IsDomain (R ⧸ Q) := isDomain _
    have : Ring.KrullDimLE 1 (R ⧸ Q) := Ring.krullDimLE_iff.mpr h.2.le
    have : (P.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime i
    have := Ideal.isMaximal_of_isPrime_of_ne_bot (P.map f) hn
    exact hP (he ▸ Ideal.comap_isMaximal_of_surjective f hf)
  rw [hb, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at he
  exact he

/-- It suffices to check the equations of the regular curve at the
nonclosed source point of an integral morphism. -/
theorem RegularSection.eq_comap_of_integral {T : Type*} [CommRing T] (h : RegularSection Q 1)
    (f : R →+* T) (hf : f.IsIntegral) (p : Ideal T) [p.IsPrime] (hp : ¬ p.IsMaximal)
    (i : Q ≤ p.comap f) : Q = p.comap f :=
  h.eq_of_le_of_not_isMaximal (fun e => hp (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
    f hf p e)) i

end IsRegularLocalRing
