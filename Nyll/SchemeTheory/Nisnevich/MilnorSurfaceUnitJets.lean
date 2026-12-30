/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceAffineJets
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet

/-! # Rational approximation to prescribed local units -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}}

theorem hasCommonAffine_of_ample (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) : HasCommonAffine X :=
  fun _ hs => Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L hL hs

section Local

variable {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}
    {a : R} {b : Rˣ}

private theorem unit_of_unit_jet (h : a - (b : R) ∈ maximalIdeal R ^ (n + 1)) :
    IsUnit a := by
  have h' := (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (Nat.succ_ne_zero n) h)
  rw [map_sub, sub_eq_zero] at h'
  exact (residue_ne_zero_iff_isUnit _).mp (h' ▸ (residue_ne_zero_iff_isUnit _).mpr b.isUnit)

private theorem principal_of_unit_jet {F : Type u} [Field F] [Algebra R F] {x y : Fˣ}
    (hx : algebraMap R F a = (x : F)) (hy : algebraMap R F (b : R) = (y : F))
    (h : a - (b : R) ∈ maximalIdeal R ^ (n + 1)) :
    x / y ∈ DVR.principal F (maximalIdeal R ^ n) := by
  have hv := unit_of_unit_jet h
  refine (DVR.mem_principal _ _ _).mpr ⟨hv.unit * b⁻¹, ?_, ?_⟩
  · have ht := Ideal.mul_mem_right (↑b⁻¹ : R) _
      (Ideal.pow_le_pow_right n.le_succ h)
    rw [Units.val_mul, hv.unit_spec]
    rwa [sub_mul, Units.mul_inv] at ht
  · rw [Units.val_mul, hv.unit_spec, Units.val_div_eq_div_val, eq_div_iff y.ne_zero, ← hy,
      ← map_mul, mul_assoc, Units.inv_mul, mul_one, hx]

end Local

variable [IsIntegral X] (hX : HasCommonAffine X) {ι : Type v} [Finite ι]
    (x : ι → X) (hx : Function.Injective x) (hc : ∀ i, IsClosed ({x i} : Set X))

local notation "F" => X.functionField

include hX hx hc in
theorem exists_rational_unit_jets (n : ι → ℕ) (b : ι → (F)ˣ)
    (hb : ∀ i, b i ∈ DVR.principal (F) (⊤ : Ideal (X.presheaf.stalk (x i)))) :
    ∃ a : (F)ˣ, ∀ i, a / b i ∈ DVR.principal (F)
      (maximalIdeal (X.presheaf.stalk (x i)) ^ n i) := by
  choose c _ hmap using fun i => (DVR.mem_principal _ _ _).mp (hb i)
  obtain ⟨a, ha⟩ := exists_rational_jets x hx hc hX (fun i => n i + 1) (fun i => c i)
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, isEmptyElim⟩
  | inr h =>
    obtain ⟨t, ht, e⟩ := ha h.some
    have hn : a ≠ 0 := ht ▸ ((unit_of_unit_jet e).map _).ne_zero
    refine ⟨Units.mk0 _ hn, fun i => ?_⟩
    obtain ⟨r, hr, he⟩ := ha i
    exact principal_of_unit_jet hr (hmap i) he

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
