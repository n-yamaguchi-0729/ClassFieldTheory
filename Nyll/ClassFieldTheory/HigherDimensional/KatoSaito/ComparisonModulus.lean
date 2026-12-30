/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Modulus
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitIndex
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineIdealSheaf

/-! # Kato–Saito moduli and boundary ideals for rings of integers

The support condition is imposed on the whole open subscheme. A nonempty
open also forces the ideal to be nonzero, including when the open has
no prescribed finite places. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K]

variable (U : (Spec (CommRingCat.of (𝓞 K))).Opens)

local notation "P" => places K (U : Set (Spec (CommRingCat.of (𝓞 K))))
local notation "BI" => BoundaryIdeal K P

theorem mem_support_integerIdeal (I : Ideal (𝓞 K)) (x : PrimeSpectrum (𝓞 K)) :
    x ∈ (specIdealSheafOrderIso (𝓞 K) I).support ↔ I ≤ x.asIdeal := by
  change x ∈ ((specIdealSheafOrderIso (𝓞 K) I).support :
    Set (Spec (CommRingCat.of (𝓞 K)))) ↔ _
  rw [specIdealSheafOrderIso_apply, Stacks.LocalCohomology.coe_support_specIdealSheaf]
  rfl

variable (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)

include hU in
theorem isModulus_integerIdeal_iff (I : Ideal (𝓞 K)) :
    (specIdealSheafOrderIso (𝓞 K) I).comap U.ι = ⊤ ↔ I ≠ ⊥ ∧ ∀ v ∈ P, ¬ I ≤ v.asIdeal := by
  rw [isModulus_iff]
  constructor
  · intro h
    refine ⟨?_, fun v hv => ?_⟩
    · obtain ⟨x, hx⟩ := hU
      intro he
      exact h x hx ((mem_support_integerIdeal K I x).mpr (he.le.trans bot_le))
    · exact fun he => h ⟨v.asIdeal, v.isPrime⟩ hv
        ((mem_support_integerIdeal K I _).mpr he)
  · rintro ⟨hi, h⟩ x hx hm
    let y : PrimeSpectrum (𝓞 K) := x
    have he := (mem_support_integerIdeal K I y).mp hm
    have hne : y.asIdeal ≠ ⊥ := fun e => hi (bot_unique (he.trans_eq e))
    exact h ⟨y.asIdeal, y.isPrime, hne⟩ hx he

/-- The ideal-sheaf correspondence restricts to the two sets of admissible moduli. -/
def boundaryIdealOrderIso (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty) :
    BI ≃o Modulus U where
  toFun I := ⟨specIdealSheafOrderIso (𝓞 K) I.val,
    (isModulus_integerIdeal_iff K U hU I.val).mpr I.property⟩
  invFun I := ⟨(specIdealSheafOrderIso (𝓞 K)).symm I.val,
    (isModulus_integerIdeal_iff K U hU _).mp (by rw [OrderIso.apply_symm_apply]; exact I.property)⟩
  left_inv _ := Subtype.ext (OrderIso.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (OrderIso.apply_symm_apply _ _)
  map_rel_iff' := (specIdealSheafOrderIso (𝓞 K)).le_iff_le

@[simp]
theorem boundaryIdealOrderIso_val (I : BI) :
    (boundaryIdealOrderIso K U hU I).val = specIdealSheafOrderIso (𝓞 K) I.val := rfl

end HigherDimensionalClassFieldTheory.KatoSaito
