/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularSectionDirection

/-! # Joining regular curves by regular surfaces in a local scheme -/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] {n : ℕ} {I J P Q : Ideal R}

theorem RegularSection.exists_curve (h : RegularSection I n) (hn : 0 < n) :
    ∃ P : Ideal R, RegularSection P 1 ∧ I ≤ P := by
  obtain ⟨hr, hd⟩ := h
  have hn' : 0 < ringKrullDim (R ⧸ I) := by rw [hd]; exact_mod_cast hn
  obtain ⟨A, _, _, _, f, hf, -⟩ := exists_dvr_quotient hn' 1 one_ne_zero
  let g := f.comp (Ideal.Quotient.mk I)
  let e := RingHom.quotientKerEquivOfSurjective (show Function.Surjective g from
    hf.comp Ideal.Quotient.mk_surjective)
  obtain ⟨hA, ha⟩ := ((isDiscreteValuationRing_tfae A).out 1 3).mp
    (show ∃ _ : IsDomain A, IsDiscreteValuationRing A from ⟨inferInstance, inferInstance⟩)
  refine ⟨RingHom.ker g, ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv e, ha, Nat.cast_one]
  intro x hx
  change f (Ideal.Quotient.mk I x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- Two regular curve germs contained in a common regular surface germ. -/
def OnRegularSurface (P Q : Ideal R) : Prop :=
  RegularSection P 1 ∧ RegularSection Q 1 ∧ ∃ J, RegularSection J 2 ∧ J ≤ P ∧ J ≤ Q

/-- Move between regular curves one surface at a time. At each step choose
a parameter in the first ideal, and then an independent parameter in
the second. The common cut still has positive dimension. -/
theorem RegularSection.curve_chain [IsLocalRing R] (h : RegularSection I (n + 2))
    (hp : RegularSection P 1) (hq : RegularSection Q 1) (ip : I ≤ P) (iq : I ≤ Q) :
    Relation.ReflTransGen OnRegularSurface P Q := by
  induction n generalizing I P Q with
  | zero => exact .single ⟨hp, hq, I, h, ip, iq⟩
  | succ n ih =>
    obtain ⟨x, hx, hx'⟩ := h.exists_curve_direction (by omega) hp
    have ha := h.cut (hp.le_maximalIdeal hx) hx'
    obtain ⟨y, hy, hy'⟩ := ha.exists_curve_direction (by omega) hq
    have hs : maximalIdeal R ^ 2 ⊔ I ≤ maximalIdeal R ^ 2 ⊔ (I ⊔ Ideal.span {x}) :=
      sup_le_sup le_rfl le_sup_left
    have hb := h.cut (hq.le_maximalIdeal hy) (fun h0 => hy' (hs h0))
    have hc := ha.cut (hq.le_maximalIdeal hy) hy'
    obtain ⟨K, hk, hK⟩ := hc.exists_curve (by omega)
    have h₁ := (sup_le_iff.mp hK).1
    have h₂ : I ⊔ Ideal.span {y} ≤ K :=
      sup_le (le_sup_left.trans h₁) (sup_le_iff.mp hK).2
    exact (ih ha hp hk (sup_le ip (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))) h₁).trans
      (ih hb hk hq h₂ (sup_le iq (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy))))

/-- The graph of regular curve germs with edges given by regular surfaces
is connected in every regular local ring of dimension at least two. -/
theorem regular_curve_chain [IsRegularLocalRing R]
    (hd : ringKrullDim R = ((n + 2 : ℕ) : WithBot ℕ∞)) (hp : RegularSection P 1)
    (hq : RegularSection Q 1) : Relation.ReflTransGen OnRegularSurface P Q :=
  (regularSection_bot hd).curve_chain hp hq bot_le bot_le

end IsRegularLocalRing
