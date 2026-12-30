/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorDVRLeading
public import Nyll.SchemeTheory.Nisnevich.MilnorAngular

/-! # Tame parameters associated to a discrete valuation ring -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.DVR

open IsDiscreteValuationRing IsLocalRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {π : R} (hπ : Irreducible π)

/-- Clearing the smallest common pole yields the four possible reductions
of the pair. The residues of the unit parts are always nonzero. -/
theorem angular_pair (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
    (ord F hπ a = 0 ∧ angular F hπ a = 1) ∨
    (ord F hπ b = 0 ∧ angular F hπ b = 1) ∨
    (ord F hπ a = 0 ∧ ord F hπ b = 0 ∧
      (angular F hπ a : ResidueField R) + (angular F hπ b : ResidueField R) = 1) ∨
    (ord F hπ a = ord F hπ b ∧ angular F hπ b = -angular F hπ a) := by
  let t := max 0 (max (-ord F hπ a) (-ord F hπ b))
  have he := leading_pair F hπ a b h t (by unfold t; omega)
    (by unfold t; omega) (by unfold t; omega)
  by_cases ha : ord F hπ a + t = 0
  · rw [ite_eq_left ha] at he
    by_cases hb : ord F hπ b + t = 0
    · rw [ite_eq_left hb] at he
      by_cases ht : t = 0
      · rw [ite_eq_left ht] at he
        exact .inr (.inr (.inl ⟨by omega, by omega, he⟩))
      · rw [ite_eq_right ht] at he
        exact .inr (.inr (.inr ⟨by omega, Units.ext (eq_neg_of_add_eq_zero_right he)⟩))
    · rw [ite_eq_right hb, add_zero] at he
      by_cases ht : t = 0
      · rw [ite_eq_left ht] at he
        exact .inl ⟨by omega, Units.ext he⟩
      · rw [ite_eq_right ht] at he
        exact ((angular F hπ a).ne_zero he).elim
  · rw [ite_eq_right ha, zero_add] at he
    by_cases hb : ord F hπ b + t = 0
    · rw [ite_eq_left hb] at he
      by_cases ht : t = 0
      · rw [ite_eq_left ht] at he
        exact .inr (.inl ⟨by omega, Units.ext he⟩)
      · rw [ite_eq_right ht] at he
        exact ((angular F hπ b).ne_zero he).elim
    · have ht : t = 0 := by unfold t at *; omega
      rw [ite_eq_right hb, ite_eq_left ht] at he
      exact (zero_ne_one he).elim

/-- Order and angular component for the fraction field of the DVR. -/
def parameters : TameParameters F (ResidueField R) where
  ord := ord F hπ
  ac := angular F hπ
  ord_mul := ord_mul F hπ
  pair := angular_pair F hπ

theorem ord_irreducible {ρ : R} (hρ : Irreducible ρ) :
    ord F hπ (uniformizer F hρ) = 1 := by
  obtain ⟨u, hu⟩ := associated_of_irreducible R hπ hρ
  have he : uniformizer F hρ = uniformizer F hπ * unitInField R F u := by
    apply Units.ext
    change algebraMap R F ρ = algebraMap R F π * algebraMap R F (u : R)
    rw [← map_mul, hu]
  rw [he, ord_mul, ord_uniformizer, ord_unit, add_zero]

/-- The order is independent of the uniformizer, even on fractions with poles. -/
theorem ord_eq {ρ : R} (hρ : Irreducible ρ) (a : Fˣ) :
    ord F hπ a = ord F hρ a := by
  let m : Fˣ →* Multiplicative ℤ :=
    (MonoidHom.snd _ _).comp (coordinates F hπ).toMonoidHom
  have hp : ord F hπ (uniformizer F hρ ^ ord F hρ a) = ord F hρ a := by
    change (m _).toAdd = _
    rw [map_zpow, show m (uniformizer F hρ) = Multiplicative.ofAdd 1 from
      congrArg Multiplicative.ofAdd (ord_irreducible F hπ hρ)]
    change ord F hρ a • (1 : ℤ) = _
    rw [zsmul_eq_mul, Int.cast_id, mul_one]
  conv_lhs => rw [← unitPart_mul_pow F hρ a, ord_mul, ord_unit, zero_add, hp]

end AlgebraicGeometry.RingMilnor.DVR
