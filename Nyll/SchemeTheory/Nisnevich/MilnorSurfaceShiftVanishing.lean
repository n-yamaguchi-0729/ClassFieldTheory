/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftRatio

/-! # Vanishing for a generic congruence against a prime germ

The first entry is congruent to one at the generic points of the modulus.
Its numerator and denominator at the chosen closed point avoid the prime
of the second entry. The Steinberg relation separates all exceptional
points of the two entries, reducing to global reciprocity. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (I : X.IdealSheafData) {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hf : (boundaryGenerics I).Finite) (x : Boundary I)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x.val.val
local notation "ι" => algebraMap (R) (F)

include hχ hX hd hr hf in
theorem surfaceCharacter_prime_ratio {u a b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (ha : GenericallyRegular I a) (hb : GenericallyRegular I b)
    {a₀ b₀ n : R} (ea : (a : F) = ι a₀) (eb : (b : F) = ι b₀)
    (eu : (u : F) * a = ι (a₀ + n)) (hn : n ∈ I.stalkIdeal x.val.val)
    (hp : Prime b₀) (hnd : ¬ b₀ ∣ a₀ * (a₀ + n)) :
    surfaceCharacter I χ x (fieldPair u b) = 0 := by
  obtain ⟨s, hs, hx, marks, good⟩ := exists_separating_set I hf x hu ha hb
  obtain ⟨t, r, c, l, d₀, w, d, hl, er, ec, ed, ew, hw⟩ :=
    exists_shifted_ratio I s x hX (hd x) hs hx hn hp hnd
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
