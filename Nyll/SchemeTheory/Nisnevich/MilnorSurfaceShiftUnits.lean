/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceSteinbergShift
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftPrecision
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation

/-! # Moving a symbol with a prescribed denominator jet

A shift obtained by approximation has two unit errors and a principal
unit error. The first two are invisible when paired with either of the
functions satisfying the generic modulus. The third is invisible in
every pairing.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.Surface

variable {F : Type u} [Field F] {A : Type v} [AddCommGroup A] (φ : K F 2 →+ A)
    {u w a b d : Fˣ}

theorem fieldPair_shift_of_units (U : Subgroup Fˣ) {r c l : Fˣ}
    (hr : r ∈ U) (hc : c ∈ U) (hl : l ∈ U) (hm : (-1 : Fˣ) ∈ U)
    (hu : ∀ v ∈ U, φ (fieldPair u v) = 0)
    (hw : ∀ v ∈ U, φ (fieldPair w v) = 0)
    (hp : ∀ v, φ (fieldPair l v) = 0)
    (h₁ : φ (fieldPair u (w * d)) = 0) (h₂ : φ (fieldPair w a) = 0)
    (h₃ : φ (fieldPair w b) = 0)
    (ha : (a : F) + ↑(b * r) = ↑(d * c))
    (hq : (u : F) * a + ↑(b * r) = (↑(w * l) : F) * ↑(d * c)) :
    φ (fieldPair u b) = 0 := by
  have he (v : Fˣ) : φ (fieldPair (w * l) v) = φ (fieldPair w v) := by
    rw [fieldPair_mul_left, map_add, hp v, add_zero]
  have hz : φ (fieldPair u (b * r)) = 0 := by
    apply fieldPair_shift_vanish φ u (w * l) a (b * r) (d * c) ha hq
    · rw [show w * l * (d * c) = w * d * (l * c) by ac_rfl, fieldPair_mul_right,
        map_add, h₁, hu _ (U.mul_mem hl hc), add_zero]
    · rw [he, h₂]
    · rw [he, fieldPair_mul_right, map_add, h₃, hw _ hr, add_zero]
    · rw [he, hw _ hm]
  rwa [fieldPair_mul_right, map_add, hu _ hr, add_zero] at hz

variable {R : Type u} [CommRing R] [Algebra R F] (J : Ideal R)

local notation "U" => DVR.principal F (⊤ : Ideal R)
local notation "ι" => algebraMap R F

theorem fieldPair_shift_of_germs {a₀ b₀ n d₀ : R} {r c l : Rˣ}
    (hl : (l : R) - 1 ∈ J)
    (ha : a₀ + b₀ * r = d₀ * c)
    (hq : a₀ + n + b₀ * r = (d₀ + n) * c * l)
    (ea : (a : F) = ι a₀) (eb : (b : F) = ι b₀) (ed : (d : F) = ι d₀)
    (eu : (u : F) * a = ι (a₀ + n)) (ew : (w : F) * d = ι (d₀ + n))
    (hu : ∀ v ∈ U, φ (fieldPair u v) = 0)
    (hw : ∀ v ∈ U, φ (fieldPair w v) = 0)
    (hp : ∀ v ∈ DVR.principal F J, ∀ z, φ (fieldPair v z) = 0)
    (h₁ : φ (fieldPair u (w * d)) = 0) (h₂ : φ (fieldPair w a) = 0)
    (h₃ : φ (fieldPair w b) = 0) : φ (fieldPair u b) = 0 := by
  have hreg (v : Rˣ) : DVR.unitInField R F v ∈ U :=
    (DVR.mem_principal _ _ _).mpr ⟨v, Submodule.mem_top, rfl⟩
  have hneg : (-1 : Fˣ) ∈ U :=
    (DVR.mem_principal _ _ _).mpr ⟨-1, Submodule.mem_top, by
      rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]⟩
  apply fieldPair_shift_of_units φ U (hreg r) (hreg c) (hreg l) hneg hu hw
    (hp _ ((DVR.mem_principal _ _ _).mpr ⟨l, hl, rfl⟩)) h₁ h₂ h₃
  · change (a : F) + (b : F) * ι r = (d : F) * ι c
    rw [ea, eb, ed, ← map_mul, ← map_add, ha, map_mul]
  · change (u : F) * a + (b : F) * ι r = (w : F) * ι l * ((d : F) * ι c)
    rw [eu, eb, ← map_mul, ← map_add, hq, map_mul, map_mul, ← ew]
    ac_rfl

end AlgebraicGeometry.RingMilnor.Surface
