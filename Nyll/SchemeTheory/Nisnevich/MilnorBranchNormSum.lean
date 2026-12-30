/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchIsolate
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurvePrincipal

/-! # Recovering individual branch symbols from a pushforward identity

Weak approximation separates one branch from the full finite set of
points in a pushforward of the divisor. Other fibres contribute zero
by preservation of the modulus under the norm. At the selected place,
the local norm formula recovers the original symbol.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open DVR

variable [IsIntegral X] [IsIntegral Y] [Y.IsSeparated]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)
    {ι κ : Type*} [Finite κ] (p : ι → closedPoints X) (hp : Function.Injective p)
    (q : κ → closedPoints Y) (hq : Function.Injective q)
    (hc : ∀ i (y : Y), f y = (p i).val → ∃ j, (q j).val = y)
    {C : Type v} [AddCommGroup C]
    (χ : ι → Additive X.functionFieldˣ →+ C)
    (ψ : κ → Additive Y.functionFieldˣ →+ C)
    (hχ : ∀ i (a : X.functionFieldˣ), a ∈ principal X.functionField (I.stalkIdeal (p i).val) →
      χ i (ofMul a) = 0)
    (hψ : ∀ j (b : Y.functionFieldˣ), b ∈ principal Y.functionField
      ((I.comap f).stalkIdeal (q j).val) → ψ j (ofMul b) = 0)
    (hsum : ∀ b : Y.functionFieldˣ,
      (∑ᶠ j, ψ j (ofMul b)) = ∑ᶠ i, χ i (ofMul (denseFieldNorm f hf b)))

include hdX hdY hi hp hq hc hχ hψ hsum in
theorem character_of_norm_sum (i : ι) (j : κ) (hx : (p i).val ∈ I.support)
    (hy : f (q j).val = (p i).val)
    (hm : (maximalIdeal (X.presheaf.stalk (f (q j).val))).map (f.stalkMap (q j).val).hom =
      maximalIdeal (Y.presheaf.stalk (q j).val))
    (hs : Function.Surjective (ResidueField.map (f.stalkMap (q j).val).hom))
    (a : X.functionFieldˣ) :
    ψ j (ofMul (Units.map (f.denseFieldMap hf).toMonoidHom a)) = χ i (ofMul a) := by
  let u := Units.map (f.denseFieldMap hf).toMonoidHom a
  obtain ⟨b, hb, ho⟩ := exists_single_curve_unit hdY (I.comap f)
    (comap_avoids_generic I f hf hi) q hq j u
  have e : ψ j (ofMul b) = ψ j (ofMul u) := by
    rw [← sub_eq_zero, ← map_sub, ← ofMul_div]
    exact hψ j _ hb
  have h₁ (l : κ) (hl : l ≠ j) : ψ l (ofMul b) = 0 := hψ l b (ho l hl)
  have h₂ (k : ι) (hk : k ≠ i) : χ k (ofMul (denseFieldNorm f hf b)) = 0 := by
    apply hχ
    apply denseFieldNorm_mem_principal hdX hdY f hf (p k) I
    intro y he
    obtain ⟨l, rfl⟩ := hc k y he
    exact ho l (by
      rintro rfl
      exact hk (hp (Subtype.ext (he.symm.trans hy))))
  have h := hsum b
  rw [finsum_eq_single _ j h₁, finsum_eq_single _ i h₂] at h
  refine e.symm.trans (h.trans (character_norm_at hdX hdY f hf (p i) I hi hx
    (χ i) (hχ i) (q j) hy hm hs a b hb ?_))
  intro z hz hn
  obtain ⟨l, hl⟩ := hc i z.val hz
  have ht : q l = z := Subtype.ext hl
  subst z
  exact ho l (fun h => hn (congrArg q h))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
