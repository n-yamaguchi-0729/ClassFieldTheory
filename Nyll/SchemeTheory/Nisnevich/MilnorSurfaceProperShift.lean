/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceProperIntersection
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftRatio

import Nyll.SchemeTheory.Nisnevich.PunctureCohomology

/-! # Vanishing for properly intersecting ratios on a normal surface

Shift the denominator near the point under consideration and preserve
invertibility at all other exceptional points. The Steinberg identity
then separates the supports, allowing global reciprocity to apply.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (I : X.IdealSheafData)

section Ratio

variable (s : Set (Boundary I)) (x : Boundary I)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x.val.val
local notation "ι" => algebraMap (R) (F)

theorem exists_proper_shifted_ratio (hX : HasCommonAffine X) (hd : coheight x.val.val = 2)
    (hs : s.Finite) (hx : x ∈ s) {a b n : R}
    (hn : n ∈ I.stalkIdeal x.val.val) (hb : b ≠ 0) (hu : ¬ IsUnit b)
    (ha : ∀ p : HeightOnePrime (R), b ∈ p.val.asIdeal → a * (a + n) ∉ p.val.asIdeal) :
    ∃ (t r c l : (R)ˣ) (d₀ : R) (w d : X.functionFieldˣ),
      (l : R) - 1 ∈ I.stalkIdeal x.val.val ∧
      a * t + b * r = d₀ * c ∧ a * t + n * t + b * r = (d₀ + n * t) * c * l ∧
      (d : F) = ι d₀ ∧ (w : F) * d = ι (d₀ + n * t) ∧
      ∀ y ∈ s, y ≠ x → w ∈ principalAt I y.val.val ∧ w * d ∈ regularUnits y.val.val := by
  let g := fun y : Boundary I => y.val.val
  obtain ⟨U, hU, h⟩ := hX _ (hs.image g)
  have hi (y : Boundary I) (hy : y ∈ s) : y.val.val ∈ U := h (Set.mem_image_of_mem _ hy)
  obtain ⟨N, t, hN, et⟩ := exists_lift_stalkIdeal I hU _ (hi x hx) hn
  obtain ⟨m, hm⟩ := exists_proper_shift_precision (Puncture.dim_two_iff.mpr hd) _ hn hb hu ha t
  obtain ⟨D, eD, hD⟩ := exists_unit_jet_section I hU s hs hi x hx (a * t + b) m
  obtain ⟨h₁, h₂, r, c, l, hl, hr, hc⟩ := hm _ eD
  obtain ⟨w, d, ed, ew, he⟩ := exists_marked_ratio I s x hU (hi x hx) D N hN hD h₁
    (by rw [map_add, et]; exact h₂)
  rw [map_add, et] at ew
  exact ⟨t, r, c, l, _, w, d, hl, hr, hc, ed, ew, he⟩

end Ratio

variable [IsNormal X] [JacobsonSpace X]
    {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hf : (boundaryGenerics I).Finite) (x : Boundary I)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x.val.val
local notation "ι" => algebraMap (R) (F)

include hχ hX hd hr hf in
theorem surfaceCharacter_proper_ratio {u a b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (ha : GenericallyRegular I a) (hb : GenericallyRegular I b)
    {a₀ b₀ n : R} (ea : (a : F) = ι a₀) (eb : (b : F) = ι b₀)
    (eu : (u : F) * a = ι (a₀ + n)) (hn : n ∈ I.stalkIdeal x.val.val)
    (hp : ¬ IsUnit b₀)
    (hnd : ∀ p : HeightOnePrime (R), b₀ ∈ p.val.asIdeal → a₀ * (a₀ + n) ∉ p.val.asIdeal) :
    surfaceCharacter I χ x (fieldPair u b) = 0 := by
  have hb₀ : b₀ ≠ 0 := fun e => b.ne_zero (by rw [eb, e, map_zero])
  obtain ⟨s, hs, hx, marks, good⟩ := exists_separating_set I hf x hu ha hb
  obtain ⟨t, r, c, l, d₀, w, d, hl, er, ec, ed, ew, hw⟩ :=
    exists_proper_shifted_ratio I s x hX (hd x) hs hx hn hb₀ hp hnd
  have hw' : GenericallyPrincipal I w := by
    intro η hη h
    obtain ⟨y, hy, hyx, he⟩ := marks _ ⟨hη, h⟩
    exact he.mem_open (isOpen_principalAt I w) (hw y hy hyx).1
  have h₁ : surfaceCharacter I χ x (fieldPair u (w * d)) = 0 := by
    apply surfaceCharacter_separated I χ hχ hX hd hr x hu
    intro y hy
    by_cases h : y ∈ s
    · exact Or.inr (hw y h hy).2
    · exact Or.inl (good y h).1
  have h₂ : surfaceCharacter I χ x (fieldPair w a) = 0 := by
    apply surfaceCharacter_separated I χ hχ hX hd hr x hw'
    intro y hy
    by_cases h : y ∈ s
    · exact Or.inl (hw y h hy).1
    · exact Or.inr (good y h).2.1
  have h₃ : surfaceCharacter I χ x (fieldPair w b) = 0 := by
    apply surfaceCharacter_separated I χ hχ hX hd hr x hw'
    intro y hy
    by_cases h : y ∈ s
    · exact Or.inl (hw y h hy).1
    · exact Or.inr (good y h).2.2
  let t' := DVR.unitInField (R) (F) t
  have ht : t' ∈ regularUnits x.val.val :=
    (DVR.mem_principal _ _ _).mpr ⟨t, Submodule.mem_top, rfl⟩
  have eat : (↑(a * t') : F) = ι (a₀ * t) := by
    change (a : F) * ι t = _
    rw [ea, map_mul]
  have eut : (u : F) * ↑(a * t') = ι (a₀ * t + n * t) := by
    change (u : F) * ((a : F) * ι t) = _
    rw [← mul_assoc, eu, ← map_mul, add_mul]
  apply fieldPair_shift_of_germs (surfaceCharacter I χ x) _ hl er ec eat eb ed eut ew
    (fun _ h => surfaceCharacter_regularUnits I χ hχ hX hd hr x hu h)
    (fun _ h => surfaceCharacter_regularUnits I χ hχ hX hd hr x hw' h)
    (fun _ h => surfaceCharacter_principal I χ hχ x h) h₁ _ h₃
  rw [fieldPair_mul_right, map_add, h₂, surfaceCharacter_regularUnits I χ hχ hX hd hr x hw' ht,
    add_zero]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
