/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceUnitJets
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFieldPair

/-! # Isolating a local term in a surface reciprocity sum

Fix the first rational function. Assume only finitely many places can
contribute, the local maps kill deep unit jets in the second entry, and
the sum on global pairs is zero. Each individual pairing then vanishes
on every unit of its local ring. -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] {ι : Type v} {A : Type w} [AddCommGroup A]
    (hX : HasCommonAffine X) (x : ι → X)
    (hx : Function.Injective x) (hc : ∀ i, IsClosed ({x i} : Set X))

local notation "F" => X.functionField

/-- Rational functions that are units at a given point. -/
abbrev regularUnits (y : X) := DVR.principal (F) (⊤ : Ideal (X.presheaf.stalk y))

/-- The principal units of the indicated order at a point. -/
abbrev jetUnits (y : X) (n : ℕ) :=
  DVR.principal (F) (maximalIdeal (X.presheaf.stalk y) ^ n)

variable (Φ : ι → (RingMilnor.K X.functionField 2 →+ A))
    (u : X.functionFieldˣ) (s : Set ι) (hs : s.Finite)
    (hgood : ∀ i ∉ s, ∀ b, Φ i (fieldPair u b) = 0)
    (hjet : ∀ i, ∃ n, ∀ b ∈ jetUnits (x i) n, Φ i (fieldPair u b) = 0)
    (hsum : ∀ b, ∑ᶠ i, Φ i (fieldPair u b) = 0)

include hX hx hc hs hgood hjet hsum in
theorem vanishing_on_regularUnits (i : ι) {v : (F)ˣ} (hv : v ∈ regularUnits (x i)) :
    Φ i (fieldPair u v) = 0 := by
  classical
  by_cases hi : i ∈ s
  · let := hs.fintype
    choose n hn using (fun j => hjet j)
    let b (j : s) : (F)ˣ := if j.val = i then v else 1
    have hb (j : s) : b j ∈ regularUnits (x j.val) := by
      by_cases h : j.val = i
      · rw [show b j = v from ite_eq_left h, h]
        exact hv
      · rw [show b j = 1 from ite_eq_right h]
        exact Subgroup.one_mem _
    obtain ⟨a, ha⟩ := exists_rational_unit_jets hX (fun j : s => x j.val)
      (hx.comp Subtype.val_injective) (fun j => hc j.val) (fun j => n j.val) b hb
    have he (j : s) : Φ j.val (fieldPair u a) = Φ j.val (fieldPair u (b j)) := by
      have h := hn j.val _ (ha j)
      rw [fieldPair_div_right, map_sub, sub_eq_zero] at h
      exact h
    have ho (j : ι) (hj : j ≠ i) : Φ j (fieldPair u a) = 0 := by
      by_cases h : j ∈ s
      · have hz := he ⟨j, h⟩
        rw [show b ⟨j, h⟩ = 1 from ite_eq_right hj, fieldPair_one_right, map_zero] at hz
        exact hz
      · exact hgood j h _
    have hz := hsum a
    rw [finsum_eq_single _ i ho, he ⟨i, hi⟩,
      show b ⟨i, hi⟩ = v from ite_eq_left rfl] at hz
    exact hz
  · exact hgood i hi v

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
