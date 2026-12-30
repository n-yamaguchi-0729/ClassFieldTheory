/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftScale
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftSections

import Nyll.SchemeTheory.Nisnevich.PunctureCohomology

/-! # A shifted ratio with prescribed boundary behaviour

Shift a denominator by a prime element at one closed point. An approximation
in the maximal ideal topology suffices to ensure the two local equations.
Both terms of the ratio can thus be kept invertible at a finite set of
other closed points. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
    (s : Set (Boundary I)) (x : Boundary I)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x.val.val
local notation "ι" => algebraMap (R) (F)

theorem exists_marked_ratio {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x.val.val ∈ U) (D N : Γ(X, U)) (hN : N ∈ I.ideal ⟨U, hU⟩)
    (hD : ∀ y ∈ s, y ≠ x → y.val.val ∈ X.basicOpen D)
    (h₁ : X.presheaf.germ U x.val.val hx D ≠ 0)
    (h₂ : X.presheaf.germ U x.val.val hx (D + N) ≠ 0) :
    ∃ w d : X.functionFieldˣ, (d : F) = ι (X.presheaf.germ U x.val.val hx D) ∧
      (w : F) * d = ι (X.presheaf.germ U x.val.val hx (D + N)) ∧
      ∀ y ∈ s, y ≠ x → w ∈ principalAt I y.val.val ∧ w * d ∈ regularUnits y.val.val := by
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  have hn (t : Γ(X, U)) (h : X.presheaf.germ U x.val.val hx t ≠ 0) :
      X.germToFunctionField U t ≠ 0 := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hx]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (R) (F))).mpr h
  let d := Units.mk0 _ (hn D h₁)
  let a := Units.mk0 _ (hn (D + N) h₂)
  let w := a / d
  have hw : w * d = a := div_mul_cancel _ _
  have e : (w : F) * X.germToFunctionField U D = X.germToFunctionField U (D + N) :=
    congrArg Units.val hw
  refine ⟨w, d, (X.algebraMap_germ_eq_germToFunctionField hx _).symm,
    e.trans (X.algebraMap_germ_eq_germToFunctionField hx _).symm, fun y hy h => ?_⟩
  exact ⟨principalAt_of_shift I hU hN e y.property (hD y hy h),
    regularUnits_of_section (congrArg Units.val hw)
      (mem_basicOpen_add_of_mem_ideal I hU D N hN _ y.property (hD y hy h))⟩

variable [IsNoetherian X]

theorem exists_shifted_ratio (hX : HasCommonAffine X) (hd : coheight x.val.val = 2)
    (hs : s.Finite) (hx : x ∈ s) {a b n : R}
    (hn : n ∈ I.stalkIdeal x.val.val) (hb : Prime b) (ha : ¬ b ∣ a * (a + n)) :
    ∃ (t r c l : (R)ˣ) (d₀ : R) (w d : X.functionFieldˣ),
      (l : R) - 1 ∈ I.stalkIdeal x.val.val ∧
      a * t + b * r = d₀ * c ∧ a * t + n * t + b * r = (d₀ + n * t) * c * l ∧
      (d : F) = ι d₀ ∧ (w : F) * d = ι (d₀ + n * t) ∧
      ∀ y ∈ s, y ≠ x → w ∈ principalAt I y.val.val ∧ w * d ∈ regularUnits y.val.val := by
  let g := fun y : Boundary I => y.val.val
  obtain ⟨U, hU, h⟩ := hX _ (hs.image g)
  have hi (y : Boundary I) (hy : y ∈ s) : y.val.val ∈ U := h (Set.mem_image_of_mem _ hy)
  obtain ⟨N, t, hN, et⟩ := exists_lift_stalkIdeal I hU _ (hi x hx) hn
  obtain ⟨m, hm⟩ := exists_scaled_shift_precision _ (Puncture.dim_two_iff.mpr hd) hn hb ha t
  obtain ⟨D, eD, hD⟩ := exists_unit_jet_section I hU s hs hi x hx (a * t + b) m
  obtain ⟨h₁, h₂, r, c, l, hl, hr, hc⟩ := hm _ eD
  obtain ⟨w, d, ed, ew, he⟩ := exists_marked_ratio I s x hU (hi x hx) D N hN hD h₁
    (by rw [map_add, et]; exact h₂)
  rw [map_add, et] at ew
  exact ⟨t, r, c, l, _, w, d, hl, hr, hc, ed, ew, he⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
