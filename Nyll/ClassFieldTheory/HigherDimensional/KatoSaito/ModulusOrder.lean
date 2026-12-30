/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.HorizontalModulusPullback
public import Nyll.SchemeTheory.Divisors.PointIdealStalk
import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.ValuedFieldTheory.Ramification.Different.Powers

/-! # Multiplicities of moduli at discrete valuation stalks

The order uses the entire stalk ideal. In particular pulling back a power
of a boundary ideal counts its intersection multiplicity with the curve.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry TopologicalSpace IsLocalRing
open RamificationTheory.DiscreteValuationRing

namespace HigherDimensionalClassFieldTheory.KatoSaito

namespace Modulus

variable {D : Scheme.{u}} [IsIntegral D] {V : D.Opens}
    (I : Modulus V) (hV : (V : Set D).Nonempty) (x : D)

include hV in
/-- An admissible ideal on an integral scheme with nonempty interior
does not vanish at any stalk. -/
theorem stalkIdeal_ne_bot : I.val.stalkIdeal x ≠ ⊥ := by
  obtain ⟨y, hy⟩ := hV
  have h : genericPoint D ∈ Set.range (D.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes x
  obtain ⟨p, hp⟩ := h
  intro e
  have hi := (I.val.mem_support_fromSpecStalk_iff_stalkIdeal_le x p).mpr (e ▸ bot_le)
  rw [hp] at hi
  exact (isModulus_iff V I.val).mp I.property _
    ((genericPoint_specializes y).mem_open V.isOpen hy) hi

local notation "R" => D.presheaf.stalk x

variable [IsDiscreteValuationRing (D.presheaf.stalk x)]

/-- The multiplicity of a modulus at a discrete valuation stalk. -/
def orderAt : ℕ :=
  (ideal_eq_maximalIdeal_pow R (I.stalkIdeal_ne_bot hV x)).choose

theorem stalkIdeal_orderAt :
    I.val.stalkIdeal x = maximalIdeal R ^ I.orderAt hV x :=
  (ideal_eq_maximalIdeal_pow R (I.stalkIdeal_ne_bot hV x)).choose_spec

theorem le_orderAt_iff (m : ℕ) :
    m ≤ I.orderAt hV x ↔ I.val.stalkIdeal x ≤ maximalIdeal R ^ m := by
  rw [I.stalkIdeal_orderAt hV x, maximalIdeal_pow_le_iff R (FractionRing R)]

theorem orderAt_pos_iff : 0 < I.orderAt hV x ↔ x ∈ I.val.support := by
  rw [show 0 < I.orderAt hV x ↔ 1 ≤ I.orderAt hV x from Iff.rfl, I.le_orderAt_iff hV x, pow_one]
  simpa only [Scheme.fromSpecStalk_closedPoint] using!
    (I.val.mem_support_fromSpecStalk_iff_stalkIdeal_le x (closedPoint R)).symm

theorem orderAt_anti : Antitone (fun J : Modulus V => J.orderAt hV x) := by
  intro A B h
  exact (A.le_orderAt_iff hV x _).mpr
    ((Scheme.IdealSheafData.stalkIdeal_mono h x).trans_eq (B.stalkIdeal_orderAt hV x))

theorem orderAt_joint (J : Modulus V) :
    (joint V I J).orderAt hV x = I.orderAt hV x + J.orderAt hV x := by
  apply le_antisymm
  · rw [← maximalIdeal_pow_le_iff R (FractionRing R), ← stalkIdeal_orderAt, pow_add,
      ← I.stalkIdeal_orderAt, ← J.stalkIdeal_orderAt]
    exact (Scheme.IdealSheafData.stalkIdeal_mul I.val J.val x).ge
  · rw [le_orderAt_iff, pow_add, ← I.stalkIdeal_orderAt, ← J.stalkIdeal_orderAt]
    exact (Scheme.IdealSheafData.stalkIdeal_mul I.val J.val x).le

theorem orderAt_eq_iff (m : ℕ) :
    I.orderAt hV x = m ↔ I.val.stalkIdeal x = maximalIdeal R ^ m := by
  rw [I.stalkIdeal_orderAt hV x, le_antisymm_iff (a := maximalIdeal _ ^ _),
    maximalIdeal_pow_le_iff R (FractionRing R), maximalIdeal_pow_le_iff R (FractionRing R)]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

end Modulus

open CategoryTheory

variable {X D : Scheme.{u}} [IsIntegral D] (U : X.Opens) (V : D.Opens)
    (g : D ⟶ X) (hg : g ⁻¹ᵁ U = V) (hV : (V : Set D).Nonempty)
    (x : D) [IsDiscreteValuationRing (D.presheaf.stalk x)]

/-- The coefficient of the pullback of a boundary power equals the intersection
multiplicity with the reduced ambient boundary times the exponent. -/
theorem orderAt_curveModulus_boundaryPower (n : ℕ) :
    (curveModulus U V g hg (boundaryPower U n)).orderAt hV x =
      (curveModulus U V g hg (boundaryPower U 0)).orderAt hV x * (n + 1) := by
  rw [Modulus.orderAt_eq_iff, pow_mul, ← Modulus.stalkIdeal_orderAt]
  let B := Scheme.IdealSheafData.vanishingIdeal U.compl
  change ((B ^ (n + 1)).comap g).stalkIdeal x = ((B ^ 1).comap g).stalkIdeal x ^ (n + 1)
  rw [pow_one, Scheme.IdealSheafData.stalkIdeal_comap, Scheme.IdealSheafData.stalkIdeal_pow,
    Ideal.map_pow, Scheme.IdealSheafData.stalkIdeal_comap]

theorem le_orderAt_curveModulus_boundaryPower (hx : x ∉ V) (n : ℕ) :
    n + 1 ≤ (curveModulus U V g hg (boundaryPower U n)).orderAt hV x := by
  rw [orderAt_curveModulus_boundaryPower]
  apply Nat.le_mul_of_pos_left
  rw [Modulus.orderAt_pos_iff, curveModulus_boundaryPower_support]
  exact hx


end HigherDimensionalClassFieldTheory.KatoSaito
